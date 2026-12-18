{-# LANGUAGE RebindableSyntax #-}

-- | example-filtration ⟜ Chapter 17 of Arithmetic Tensor Geometry.
--
-- @--mutant uncapped-order@ ignores the truncation level.
-- @--mutant free-orbit@ accepts polynomials that do not contain the orbit factor.
-- @--mutant short-grid@ claims that eight evaluations detect a nine-dimensional space.
-- All three mutants must fail.
module Main (main) where

import NumHask.ATG.Filtration
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | UncappedOrder | FreeOrbit | ShortGrid
  deriving (Eq, Show)

data Check = Check String Bool

orders :: [Int]
orders = [0, 0, 1, 3, 6]

lineMultiple :: Bivariate
lineMultiple = fromMaybe (error "invalid line-orbit multiple") (bivariate [((1, 1), 1), ((2, 0), -2), ((0, 1), 1), ((1, 0), -2)])

nonvanishingLine :: Bivariate
nonvanishingLine = fromMaybe (error "invalid line polynomial") (bivariate [((1, 0), 1), ((0, 0), 1)])

nonvanishingHyperbola :: Bivariate
nonvanishingHyperbola = fromMaybe (error "invalid hyperbola polynomial") (bivariate [((1, 0), 1), ((0, 1), 1)])

cappedMeanFor :: Mutant -> Maybe Rational
cappedMeanFor UncappedOrder = meanOrder orders
cappedMeanFor _ = cappedMeanOrder 3 orders

vanishesFor :: Mutant -> Bivariate -> Bool
vanishesFor FreeOrbit _ = True
vanishesFor _ polynomial = vanishesOnLineOrbit 2 polynomial

shortGridRankFor :: Mutant -> Maybe Int
shortGridRankFor ShortGrid = Just 9
shortGridRankFor _ = gridEvaluationRank 2 2 (drop 1 (gridPoints 2 2))

checks :: Mutant -> [Check]
checks mutant =
  [ Check "adapted orders agree with both filtration-dimension sums" (filtrationDimensions orders == Just [3, 2, 2, 1, 1, 1] && fmap sum (filtrationDimensions orders) == Just 10 && meanOrder orders == Just 2),
    Check "truncation caps orders and preserves the dimension identity" (cappedOrders 3 orders == Just [0, 0, 1, 3, 3] && fmap (take 3) (filtrationDimensions orders) == Just [3, 2, 2] && cappedMeanFor mutant == Just (7 / 5)),
    Check "a surviving line forces the fixed-line mean lower bound" (survivingLineBound 5 6 == Just (6 / 5) && survivingLineBound 5 6 <= meanOrder orders),
    Check "the line orbit requires exactly its linear factor" (vanishesFor mutant lineMultiple && not (vanishesFor mutant nonvanishingLine) && null (lineOrbitRemainder 2 (lineOrbitFactor 2)) && all (\n -> let x = fromIntegral n in evaluateBivariate lineMultiple x (2 * x) == 0) ([-3 .. 3] :: [Int])),
    Check "the hyperbola orbit has a one-dimensional Laurent remainder test" (vanishesOnHyperbolaOrbit hyperbolaOrbitFactor && not (vanishesOnHyperbolaOrbit nonvanishingHyperbola) && evaluateBivariate hyperbolaOrbitFactor 2 (1 / 2) == 0),
    Check "evaluation rows are tensor products and nine grid points have full rank" (evaluationRow 2 1 2 3 == Just [1, 3, 2, 6, 4, 12] && gridEvaluationCount 2 2 == Just 9 && gridEvaluationRank 2 2 (gridPoints 2 2) == Just 9),
    Check "eight evaluation functionals leave a nonzero kernel" (shortGridRankFor mutant == Just 8 && gridEvaluationRank 2 2 [(0, 0)] == Just 1),
    Check "invalid orders polynomial powers dimensions and degrees are rejected" (isNothing (meanOrder []) && isNothing (meanOrder [0, -1]) && isNothing (cappedMeanOrder (-1) orders) && isNothing (survivingLineBound 0 6) && isNothing (bivariate [((-1, 0), 1)]) && isNothing (evaluationRow (-1) 2 0 0) && isNothing (gridEvaluationCount 2 (-1)))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "uncapped-order"] -> pure UncappedOrder
    ["--mutant", "free-orbit"] -> pure FreeOrbit
    ["--mutant", "short-grid"] -> pure ShortGrid
    _ -> hPutStrLn stderr "usage: example-filtration [--mutant uncapped-order|free-orbit|short-grid]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "Mean order and order-three truncation: %s; %s\n" (show (meanOrder orders)) (show (cappedMeanFor mutant))
  printf "Line-orbit remainder for X+1: %s\n" (show (lineOrbitRemainder 2 nonvanishingLine))
  printf "Evaluation ranks for nine and eight grid points: %s; %s\n" (show (gridEvaluationRank 2 2 (gridPoints 2 2))) (show (shortGridRankFor mutant))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "filtration witnesses passed"
    else hPutStrLn stderr "filtration witnesses failed" >> exitFailure
