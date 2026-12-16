{-# LANGUAGE RebindableSyntax #-}

-- | Functional obstructions and inconclusive finite searches for asymptotic restriction.
module Main (main) where

import Circuit.Spectrum.Functional
import Circuit.Spectrum.Restriction
import Data.List.NonEmpty (NonEmpty (..))
import Example.PolytopeData
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Check = Check String Bool

uniformWeights :: Triple Double
uniformWeights = Triple (1 / 3) (1 / 3) (1 / 3)

axis2Weights :: Triple Double
axis2Weights = Triple 0 (1 / 2) (1 / 2)

quantumPair :: String -> MomentPolytope Double -> MomentPolytope Double -> FunctionalPair
quantumPair name demand supply = FunctionalPair name (evaluate demand) (evaluate supply)
  where
    evaluate polytope weights = entropyValue $ quantumResult $ quantumEntropy weights polytope

ghzWPair :: FunctionalPair
ghzWPair = quantumPair "uniform and simplex quantum functionals" ghzPolytope wPolytope

wGhzPair :: FunctionalPair
wGhzPair = quantumPair "uniform and simplex quantum functionals" wPolytope ghzPolytope

t10T11Pair :: FunctionalPair
t10T11Pair = quantumPair "Nurmiev T10/T11 quantum functionals" t10Polytope t11Polytope

wWPair :: FunctionalPair
wWPair = quantumPair "identical W quantum functionals" wPolytope wPolytope

simplex :: [Triple Double]
simplex = fmap (fmap fromRatio) (simplexWeights 3)

midpoint :: Triple Double -> Triple Double -> Triple Double
midpoint = liftA2 (\a b -> (a + b) / 2)

checks :: PairScreen -> PairScreen -> PairScreen -> PairScreen -> (Triple Double, Triple Double) -> [Check]
checks ghzW wGhz wW t10T11 (left, right) =
  [ Check "GHZ demand from W supply is obstructed at uniform weights" (case forwardScreen ghzW of Obstructed obstructions -> any (\obstruction -> obstructionWeights obstruction == uniformWeights && obstructionDemand obstruction > obstructionSupply obstruction) obstructions; NoSampledObstruction -> False),
    Check "W demand from GHZ supply has no sampled forward obstruction" (pairClassification wGhz == BackwardObstructed && forwardScreen wGhz == NoSampledObstruction),
    Check "published T10/T11 crossings certify two-way incomparability" (pairClassification t10T11 == Incomparable),
    Check "a sample without either-direction obstruction is inconclusive" (pairClassification wW == Inconclusive && forwardScreen wW == NoSampledObstruction && backwardScreen wW == NoSampledObstruction),
    Check "crossing refinement retains opposite signs in a tight bracket" (functionalDifference t10T11Pair left * functionalDifference t10T11Pair right <= 0 && sum (fmap abs (liftA2 (-) right left)) < 0.001),
    Check "the crossing midpoint separates T10 and T11" (abs (functionalDifference t10T11Pair (midpoint left right)) < 0.01)
  ]

main :: IO ()
main = do
  args <- getArgs
  case args of
    [] -> pure ()
    _ -> hPutStrLn stderr "usage: example-asymptotic-restriction" >> exitFailure
  let ghzW = screenPair 1e-7 [ghzWPair] simplex
      wGhz = screenPair 1e-7 [wGhzPair] simplex
      wW = screenPair 1e-7 [wWPair] simplex
      t10T11 = screenPair 1e-7 [t10T11Pair] [uniformWeights, axis2Weights]
      bracket = refineCrossing 12 t10T11Pair uniformWeights axis2Weights
      results = checks ghzW wGhz wW t10T11 bracket
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "GHZ from W: %s; W from GHZ: %s; W from W: %s; T10/T11: %s\n" (show (pairClassification ghzW)) (show (pairClassification wGhz)) (show (pairClassification wW)) (show (pairClassification t10T11))
  case forwardScreen ghzW of
    Obstructed (obstruction :| _) -> printf "GHZ/W obstruction: demand %.12f supply %.12f\n" (obstructionDemand obstruction) (obstructionSupply obstruction)
    NoSampledObstruction -> pure ()
  printf "T10/T11 crossing differences: %.12f %.12f\n" (functionalDifference t10T11Pair uniformWeights) (functionalDifference t10T11Pair axis2Weights)
  if all (\(Check _ ok) -> ok) results
    then putStrLn "asymptotic restriction witnesses passed"
    else hPutStrLn stderr "asymptotic restriction witnesses failed" >> exitFailure
