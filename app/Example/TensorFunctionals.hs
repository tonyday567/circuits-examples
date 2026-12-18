{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Quantum and fixed-support functionals checked against independent SciPy oracles.
module Main (main) where

import Example.Oracle
import Example.PolytopeData
import GHC.TypeNats (KnownNat, type (+))
import NumHask.ATG.Functional
import NumHask.ATG.Support
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | Uniform | Vertex
  deriving (Eq, Show)

data Check = Check String Bool

uniformWeights :: Triple Double
uniformWeights = Triple (1 / 3) (1 / 3) (1 / 3)

axis2Weights :: Triple Double
axis2Weights = Triple 0 (1 / 2) (1 / 2)

nearPoint :: Double -> Double -> Bool
nearPoint x y = abs (x - y) < 1e-6

oracleCheck :: Oracles -> String -> String -> Double -> Check
oracleCheck oracles name key actual = Check name (maybe False (near actual) (lookup key oracles))

quantumValue :: Mutant -> Triple Double -> MomentPolytope Double -> Double
quantumValue mutant weights polytope = case mutant of
  Vertex -> maximum $ fmap (weightedEntropy weights) (polytopeVertices polytope)
  _ -> entropyValue $ quantumResult $ quantumEntropy weights polytope

supportValue :: (KnownNat n, KnownNat m, KnownNat k, Eq a, Additive a) => Mutant -> Triple Double -> F.Array '[n, m, k] a -> Maybe Double
supportValue mutant weights tensor = do
  polytope <- supportPolytope tensor
  pure $ case mutant of
    Uniform -> weightedEntropy weights $ entropyPoint $ maximumEntropyWith (defaultEntropyConfig {entropyMaxIterations = 0}) weights (polytopeVertices polytope)
    _ -> entropyValue $ maximumEntropy weights (polytopeVertices polytope)

smallCW :: forall q a. (KnownNat (q + 1), Additive a, Multiplicative a) => F.Array '[q + 1, q + 1, q + 1] a
smallCW = F.tabulate entry
  where
    entry s = bool zero one ((i == 0 && j == k && j > 0) || (j == 0 && i == k && i > 0) || (k == 0 && i == j && i > 0))
      where
        is = S.fromFins s
        i = S.getDimL 0 is
        j = S.getDimL 1 is
        k = S.getDimL 2 is

bigCW :: forall q a. (KnownNat q, KnownNat (q + 2), Additive a, Multiplicative a) => F.Array '[q + 2, q + 2, q + 2] a
bigCW = F.tabulate entry
  where
    q = S.sizeOf @'[q]
    entry s = bool zero one (small || extra)
      where
        is = S.fromFins s
        i = S.getDimL 0 is
        j = S.getDimL 1 is
        k = S.getDimL 2 is
        small = (i == 0 && j == k && inSmall j) || (j == 0 && i == k && inSmall i) || (k == 0 && i == j && inSmall i)
        extra = (i == 0 && j == 0 && k == q + 1) || (i == 0 && k == 0 && j == q + 1) || (j == 0 && k == 0 && i == q + 1)
        inSmall index = index > 0 && index <= q

smallCWFormula :: Int -> Double
smallCWFormula q = logBase 2 3 - 2 / 3 + (2 / 3) * logBase 2 (fromIntegral q)

bigCWFormula :: Int -> Double
bigCWFormula q = g optimalB
  where
    q' = fromIntegral q
    g b =
      -(2 * b * q' * logBase 2 (2 * b))
        - ((1 - 3 * b * q') * logBase 2 ((1 - 3 * b * q') / 3))
        / 3
        - (b * q' + 2 * (1 - 3 * b * q') / 3)
        * logBase 2 (b * q' + 2 * (1 - 3 * b * q') / 3)
    optimalB
      | q == 1 = q' / (2 * (-4 + q' * q')) + sqrt ((32 + q' * q') / (-4 + q' * q') ^ (2 :: Int)) / 6
      | q == 2 = 1 / 9
      | otherwise = (3 * q' - sqrt (32 + q' * q')) / (6 * (-4 + q' * q'))

smallCheck :: forall q. (KnownNat (q + 1)) => Mutant -> Oracles -> Int -> Check
smallCheck mutant oracles q = Check ("small CW fixed support and formula at q=" <> show q) ok
  where
    actual = supportValue mutant uniformWeights (smallCW @q @Int)
    key = "small_cw_" <> show q
    ok = case actual of
      Just value -> near value (smallCWFormula q) && maybe False (near value) (lookup key oracles)
      Nothing -> False

bigCheck :: forall q. (KnownNat q, KnownNat (q + 2)) => Mutant -> Oracles -> Int -> Check
bigCheck mutant oracles q = Check ("big CW support and irreversibility barrier at q=" <> show q) ok
  where
    actual = supportValue mutant uniformWeights (bigCW @q @Int)
    key = "big_cw_" <> show q
    barrierKey = "big_cw_barrier_" <> show q
    barrier = 2 * logBase 2 (fromIntegral q + 2) / bigCWFormula q
    ok = case actual of
      Just value -> near value (bigCWFormula q) && maybe False (near value) (lookup key oracles) && maybe False (near barrier) (lookup barrierKey oracles)
      Nothing -> False

wMarginalCheck :: Mutant -> Check
wMarginalCheck mutant = Check "W quantum maximizer has the published symmetric marginals" $ case quantumResult (quantumEntropy uniformWeights wPolytope) of
  EntropyResult _ (Marginals (Triple [a, b] [c, d] [e, f])) _ _ -> mutant /= Vertex && all (uncurry nearPoint) [(a, 2 / 3), (b, 1 / 3), (c, 2 / 3), (d, 1 / 3), (e, 2 / 3), (f, 1 / 3)]
  _ -> False

checks :: Mutant -> Oracles -> [Check]
checks mutant oracles =
  [ Check "published fixtures retain provenance and vertex counts" (polytopeSourceRevision == "3de02e880e9eab442a3bdd23914758a2e6dc3b12" && length (polytopeVertices t10Polytope) == 29 && length (polytopeVertices t11Polytope) == 31),
    Check "published fixtures are normalized moment polytopes" (all (validMomentPolytope 1e-10 uniformWeights) [wPolytope, ghzPolytope] && validMomentPolytope 1e-10 uniformWeights t10Polytope && validMomentPolytope 1e-10 uniformWeights t11Polytope),
    oracleCheck oracles "W quantum functional matches SciPy" "w_quantum_uniform" (quantumValue mutant uniformWeights wPolytope),
    wMarginalCheck mutant,
    oracleCheck oracles "binary GHZ quantum functional is one" "ghz_quantum_uniform" (quantumValue mutant uniformWeights ghzPolytope),
    Check "W and GHZ coordinate weights recover flattening-rank logarithms" (all (\weights -> near (quantumValue mutant weights wPolytope) 1 && near (quantumValue mutant weights ghzPolytope) 1) [Triple 1 0 0, Triple 0 1 0, Triple 0 0 1]),
    Check "offline Sage fixture has six facets and five vertices" (qmpSourceRevision == "6da58a4db260f4eb45e821a7b533ffbd7aeb405c" && length (polytopeFacets ghzPolytope) == 6 && length (polytopeVertices ghzPolytope) == 5),
    oracleCheck oracles "linear marginal support matches SciPy linprog" "ghz_linear_support" (supportFunction (Marginals (Triple [1, 0] [0, 0] [0, 0])) ghzPolytope),
    Check "W fixed-support and tight-Strassen claims stay distinct" (case (fixedSupportEntropy uniformWeights (smallCW @1 @Int), tightStrassenEntropy TightBasis uniformWeights (smallCW @1 @Int)) of (Just fixed, Just tight) -> supportClaim fixed == FixedBasisApproximation && supportClaim tight == TightBasisApproximation && near (entropyValue (supportResult fixed)) (entropyValue (supportResult tight)); _ -> False),
    smallCheck @1 mutant oracles 1,
    smallCheck @2 mutant oracles 2,
    smallCheck @5 mutant oracles 5,
    smallCheck @31 mutant oracles 31,
    bigCheck @1 mutant oracles 1,
    bigCheck @2 mutant oracles 2,
    bigCheck @3 mutant oracles 3,
    bigCheck @4 mutant oracles 4,
    bigCheck @5 mutant oracles 5,
    bigCheck @6 mutant oracles 6,
    oracleCheck oracles "T10 uniform quantum functional matches SciPy" "t10_uniform" (quantumValue mutant uniformWeights t10Polytope),
    oracleCheck oracles "T11 uniform quantum functional matches SciPy" "t11_uniform" (quantumValue mutant uniformWeights t11Polytope),
    oracleCheck oracles "T10 axis-two quantum functional matches SciPy" "t10_axis2" (quantumValue mutant axis2Weights t10Polytope),
    oracleCheck oracles "T11 axis-two quantum functional matches SciPy" "t11_axis2" (quantumValue mutant axis2Weights t11Polytope),
    Check "interior quantum and nonuniform support optima have small duality gaps" (entropyGap (quantumResult (quantumEntropy uniformWeights t11Polytope)) < 1e-5 && case fixedSupportEntropy uniformWeights (bigCW @2 @Int) of Just result -> entropyGap (supportResult result) < 1e-5; Nothing -> False)
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "uniform"] -> pure Uniform
    ["--mutant", "vertex"] -> pure Vertex
    _ -> hPutStrLn stderr "usage: example-tensor-functionals [--mutant uniform|vertex]" >> exitFailure
  input <- readFile "input/tensor-functional-oracles.txt"
  case parseOracles input of
    Left message -> hPutStrLn stderr message >> exitFailure
    Right oracles -> do
      let results = checks mutant oracles
      mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
      printf "W quantum: %.12f\n" (quantumValue mutant uniformWeights wPolytope)
      printf "small CW q=31 fixed support: %.12f\n" (fromMaybe (0 / 0) (supportValue mutant uniformWeights (smallCW @31 @Int)))
      printf "T10/T11 uniform: %.12f %.12f\n" (quantumValue mutant uniformWeights t10Polytope) (quantumValue mutant uniformWeights t11Polytope)
      printf "T10 gap/iterations: %.3g %d\n" (entropyGap (quantumResult (quantumEntropy uniformWeights t10Polytope))) (entropyIterations (quantumResult (quantumEntropy uniformWeights t10Polytope)))
      printf "T11 gap/iterations: %.3g %d\n" (entropyGap (quantumResult (quantumEntropy uniformWeights t11Polytope))) (entropyIterations (quantumResult (quantumEntropy uniformWeights t11Polytope)))
      if all (\(Check _ ok) -> ok) results
        then putStrLn "tensor functional witnesses passed"
        else hPutStrLn stderr "tensor functional witnesses failed" >> exitFailure
