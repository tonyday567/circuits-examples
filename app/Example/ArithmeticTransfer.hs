{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-arithmetic-transfer ⟜ Chapters 9–11 of Arithmetic Tensor Geometry.
--
-- @--mutant floor-multiple@ rounds a nearest divisible multiple downward.
-- @--mutant entry-rounding@ destroys a rank-one certificate by perturbing one
-- output entry independently. Both mutants must fail.
module Main (main) where

import NumHask.ATG.Modular
import NumHask.ATG.Planar
import NumHask.ATG.Rank
import NumHask.ATG.Transfer
import NumHask.ATG.TwoError
import NumHask.Array.Fixed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | FloorMultiple | EntryRounding
  deriving (Eq, Show)

data Check = Check String Bool

rates :: ErrorRates
rates = fromMaybe (error "invalid error rates") (errorRates 1 99 0.001)

trianglePowers :: PlanarData
trianglePowers = PlanarData 1500 1 3000 1.5

capacityBound :: Maybe Double
capacityBound = wireCapacityBound rates trianglePowers 1024

nearestFor :: Mutant -> Maybe Rational
nearestFor Exact = nearestDivisible 5 ((-64) - 1 / 8)
nearestFor FloorMultiple = Just (-96)
nearestFor EntryRounding = nearestFor Exact

roundedCertificate :: Mutant -> F.Array '[2, 2] Rational
roundedCertificate Exact = F.expand (*) (F.array @'[2] [1, 1]) (F.array [1, 1 + 1 / 8])
roundedCertificate EntryRounding = F.array [1, 1, 1, 1 + 1 / 8]
roundedCertificate FloorMultiple = roundedCertificate Exact

quadraticUnit :: Quadratic Int
quadraticUnit = fromMaybe (error "invalid quadratic unit") (powerQuadratic 2 (Quadratic 1 1))

transfer :: Maybe (TwoError '[1])
transfer = quadraticTransfer (F.array [1]) (F.array [1]) (F.array [1])

checks :: Mutant -> [Check]
checks mutant =
  [ Check "the finite-n unit-triangle bound requires at least 1419 wires" (fmap (\bound -> bound > 1418 && bound < 1419) capacityBound == Just True),
    Check "larger denominators weaken the finite bound without refuting a construction" (case errorRates 10 99 0.001 of Just weakened -> fmap (< 1100) (wireCapacityBound weakened trianglePowers 1024) == Just True; Nothing -> False),
    Check "nearest divisible rounding reconstructs the scalar example" (nearestFor mutant == Just (-64) && case nearestFor mutant of Just divisible -> isJust (twoError 3 5 0.125 (F.array @'[1] [1]) (F.array [65 + 1 / 8]) (F.array [divisible]) (F.array [(-1) / 8])); Nothing -> False),
    Check "norm and divisibility thresholds have the expected strict rates" (let alpha = logBase 2 (1 + 3 * 0.001) in fmap (\rate -> abs rate < 1e-12) (normTailRate 2 alpha 0.001) == Just True && fmap (< 0) (normTailRate 2 (alpha + 0.01) 0.001) == Just True && divisibilityExponent 2 6 8 2 == Just 0 && divisibilityExponent 2 6 8 3 == Just 8),
    Check "surviving cutoffs leave the expected fraction and reject equality" (fmap (\fraction -> abs (fraction - 0.984) < 1e-12) (survivingTerms rates 0.005 0.011) == Just True && isNothing (survivingTerms rates 0.005 0.01)),
    Check "signed permutations average the book matrix to three times the identity" (signedPermutationGram [[2, 0], [1, 1]] == Just [[3, 0], [0, 3]]),
    Check "six boundary bits determine the nine-cell modular grid" (modularGrid 2 [1, 0, 1] [0, 1, 1] == Just [[1, 0, 1], [1, 1, 0], [0, 1, 1]]),
    Check "the refined estimate is exact in the zero-error limit" (refinedPlanarBound (ErrorRates 0 0 1) 1.5 0 0 1.5 == Just 1.5),
    Check "the quadratic unit has norm one trace six and conjugate embeddings" (normQuadratic quadraticUnit == 1 && traceQuadratic quadraticUnit == 6 && case quadraticEmbeddings (fmap fromIntegral quadraticUnit :: Quadratic Double) of (positive, negative) -> positive > 5.8 && positive < 5.9 && negative > 0.17 && negative < 0.18),
    Check "quadratic transfer yields an integral mod-two decomposition" (fmap (\result -> twoErrorDenominatorBits result == 0 && twoErrorDivisibleBits result == 1 && twoErrorEpsilon result == 0 && twoErrorApproximation result == F.array [-1] && twoErrorDivisible result == F.array [2]) transfer == Just True),
    Check "the cubic trace ignores both nonconstant coefficient arrays" (cubicTrace (F.array @'[2] [1, 2] :: F.Array '[2] Int) (F.array [8, 9]) (F.array [4, 5]) == F.array [3, 6] && cubicTrace (F.array @'[2] [1, 2] :: F.Array '[2] Int) zero zero == F.array [3, 6]),
    Check "certificate precision and Minkowski budgets match the formulas" (certificateDenominatorBits 2 3 == Just 6 && fmap (\value -> abs (value - 2.4) < 1e-12) (certificateVariationBound 2 6 2 0.1) == Just True && fmap (> 0) (minkowskiVolumeBudget (TraceBudget 0.9 0.1 10 1000 1 1)) == Just True),
    Check "factor rounding preserves rank while independent entry rounding can increase it" (not (fullRank (roundedCertificate mutant)) && fullRank (roundedCertificate EntryRounding)),
    Check "invalid geometric modular and certificate inputs are rejected" (isNothing (wireCapacityBound rates trianglePowers 0) && isNothing (signedPermutationGram [[1, 2], [3]]) && isNothing (modularGrid 2 [1] [0, 1]) && isNothing (certificateDenominatorBits (-1) 3) && isNothing (certificateVariationBound 2 6 0.5 0.1) && not (validErrorRates (ErrorRates (-1) 0 2)) && isNothing (planarTwoErrorBound (ErrorRates (-1) 0 2) trianglePowers))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "floor-multiple"] -> pure FloorMultiple
    ["--mutant", "entry-rounding"] -> pure EntryRounding
    _ -> hPutStrLn stderr "usage: example-arithmetic-transfer [--mutant floor-multiple|entry-rounding]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  case capacityBound of
    Just bound -> printf "Finite wire-capacity lower bound: %.12f\n" bound
    Nothing -> putStrLn "Finite wire-capacity lower bound: invalid"
  putStrLn ("Signed-permutation Gram average: " <> show (signedPermutationGram [[2, 0], [1, 1]]))
  putStrLn ("Quadratic unit and trace: " <> show quadraticUnit <> "; " <> show (traceQuadratic quadraticUnit))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "arithmetic transfer witnesses passed"
    else hPutStrLn stderr "arithmetic transfer witnesses failed" >> exitFailure
