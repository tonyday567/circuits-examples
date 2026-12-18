{-# LANGUAGE RebindableSyntax #-}

-- | example-value ⟜ Chapter 16 of Arithmetic Tensor Geometry.
--
-- @--mutant pooled-digits@ combines both auxiliary sites before testing recovery.
-- @--mutant free-copies@ omits the auxiliary-copy allowance.
-- @--mutant reduced-labels@ incorrectly collapses distinct output basis vectors.
-- All three mutants must fail.
module Main (main) where

import Data.List (nub)
import NumHask.ATG.Rank
import NumHask.ATG.Value
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)
import Prelude qualified as P

data Mutant = Exact | PooledDigits | FreeCopies | ReducedLabels
  deriving (Eq, Show)

data Check = Check String Bool

labelValues :: [Int]
labelValues = [0, 2, 0, 1]

type DigitInput = (Integer, Integer, Integer)

digitTerms :: Int -> DigitMask -> [DigitInput]
digitTerms digits _ =
  [ (u, v, b)
  | u <- [0 .. low - 1],
    v <- [0 .. modulus - 1],
    b <- [0 .. modulus - 1]
  ]
  where
    low = 2 P.^ (1 :: Int)
    modulus = 2 P.^ digits

auxiliary :: Int -> DigitMask -> DigitInput -> Integer
auxiliary _ DirectDigit (_, v, _) = v
auxiliary digits DifferenceDigit (_, v, b) = (v - 2 P.^ (digits - 1) * b) `P.mod` (2 P.^ digits)

output :: DigitInput -> Integer
output (u, v, _) = u + 2 * v

enumeratedTerms :: Int -> DigitMask -> [(DigitInput, [Integer])]
enumeratedTerms digits mask = appendOutput output (valueTensor (digitTerms digits mask) [\(u, _, _) -> u, auxiliary digits mask])

enumeratedRanks :: Int -> DigitMask -> Maybe DigitRanks
enumeratedRanks digits mask = do
  let terms = enumeratedTerms digits mask
  base <- valueCutRank False [0] terms
  aux <- valueCutRank False [0, 1] terms
  joint <- valueCutRank False [0, 1, 2] terms
  pure (DigitRanks (fromIntegral base) (fromIntegral aux) (fromIntegral joint))

possibleOutputs :: DigitMask -> [Integer]
possibleOutputs mask = nub [labels !! 2 | ((u, _, _), labels) <- enumeratedTerms 1 mask, u == 1, labels !! 1 == 0]

recoveryTerms :: [(DigitInput, [Integer])]
recoveryTerms = valueTensor (digitTerms 1 DifferenceDigit) [\(u, _, _) -> u, \(_, _, b) -> b, auxiliary 1 DifferenceDigit, output]

recoveryRanks :: Maybe (Int, Int, Int, Int, Int, Int)
recoveryRanks = do
  firstAux <- valueCutRank False [0, 1] recoveryTerms
  firstJoint <- valueCutRank False [0, 1, 3] recoveryTerms
  secondAux <- valueCutRank False [0, 2] recoveryTerms
  secondJoint <- valueCutRank False [0, 2, 3] recoveryTerms
  bothAux <- valueCutRank False [0, 1, 2] recoveryTerms
  bothJoint <- valueCutRank False [0, 1, 2, 3] recoveryTerms
  pure (firstAux, firstJoint, secondAux, secondJoint, bothAux, bothJoint)

gainsFor :: Mutant -> Maybe (Double, Double, Double)
gainsFor PooledDigits = Just (0, 0, 0)
gainsFor _ = jointRecoveryGains 2 1

excessFor :: Mutant -> Maybe Double
excessFor FreeCopies = normalizedExcess 2 12 8 0
excessFor _ = normalizedExcess 2 12 8 2

reducedBasisRankFor :: Mutant -> Maybe Int
reducedBasisRankFor ReducedLabels = Just 1
reducedBasisRankFor _ = modularRank 2 [[1, 0, 0], [0, 0, 1]]

checks :: Mutant -> [Check]
checks mutant =
  [ Check "label rows count distinct outcomes and value cuts preserve separate sites" (labelMatrix labelValues == [[1, 0, 0], [0, 1, 0], [1, 0, 0], [0, 0, 1]] && labelRank labelValues == 3 && valueCutRank False [0, 1, 2] (enumeratedTerms 1 DifferenceDigit) == Just 8),
    Check "one direct digit adds nothing while one masked digit adds one bit" (enumeratedRanks 1 DirectDigit == digitRanks 2 1 1 DirectDigit && enumeratedRanks 1 DifferenceDigit == digitRanks 2 1 1 DifferenceDigit && fmap digitGainBits (digitRanks 2 1 1 DirectDigit) == Just 0 && fmap digitGainBits (digitRanks 2 1 1 DifferenceDigit) == Just 1),
    Check "the binary masked example retains y one and three" (possibleOutputs DirectDigit == [1] && possibleOutputs DifferenceDigit == [1, 3]),
    Check "two masked digits still leave exactly q output lifts" (enumeratedRanks 2 DifferenceDigit == digitRanks 2 1 2 DifferenceDigit && fmap digitGainBits (digitRanks 2 1 2 DifferenceDigit) == Just 1),
    Check "separate auxiliary sites recover a digit only jointly" (recoveryRanks == Just (4, 8, 4, 8, 8, 8) && gainsFor mutant == Just (1, 1, 0)),
    Check "interpolation collapses modulo q while output basis labels survive" (rationalRank [[1, 0], [1, 2]] == Just 2 && modularRank 2 [[1, 0], [1, 2]] == Just 1 && rationalRank [[1, 0, 0], [0, 0, 1]] == Just 2 && reducedBasisRankFor mutant == Just 2),
    Check "normalized excess pays the copy allowance exactly once" (excessFor mutant == Just 1),
    Check "degree and pressure bounds reproduce the worked solutions" (degreeRatioBound 2 == Just 1 && fmap (< 0.01) (degreeRatioBound 7) == Just True && pressureCrossover 0 == Just 1 && pressureCrossover 4 == Just 3 && pressureSlope 0 0 == Just 0 && pressureSlope 0 2 == Just 3 && isNothing (pressureSlope 0 1) && pressureSlope 4 2.5 == Just 1 && pressureSlope 4 4 == Just 3),
    Check "invalid moduli sizes output counts and shifts are rejected" (isNothing (digitRanks 4 1 1 DifferenceDigit) && isNothing (digitRanks 2 0 1 DifferenceDigit) && isNothing (normalizedExcess 0 12 8 2) && isNothing (degreeRatioBound (0 / 0)) && isNothing (pressureSlope (-1) 0) && isNothing (modularRank 4 [[1]]))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "pooled-digits"] -> pure PooledDigits
    ["--mutant", "free-copies"] -> pure FreeCopies
    ["--mutant", "reduced-labels"] -> pure ReducedLabels
    _ -> hPutStrLn stderr "usage: example-value [--mutant pooled-digits|free-copies|reduced-labels]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "One-masked-digit ranks (base, auxiliary, joint): %s\n" (show (digitRanks 2 1 1 DifferenceDigit))
  printf "Two-masked-digit gain: %.12f bits\n" (maybe 0 digitGainBits (digitRanks 2 1 2 DifferenceDigit))
  printf "Normalized excess: %.12f\n" (fromMaybe 0 (excessFor mutant))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "value witnesses passed"
    else hPutStrLn stderr "value witnesses failed" >> exitFailure
