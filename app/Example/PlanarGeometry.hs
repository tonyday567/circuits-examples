{-# LANGUAGE RebindableSyntax #-}

-- | example-planar-geometry ⟜ smooth maxima and planar placement bounds.
--
-- @--mutant naive-overflow@ evaluates the logarithmic sum directly and must
-- fail on large finite costs that the stable implementation handles.
module Main (main) where

import Data.List.NonEmpty (NonEmpty (..))
import NumHask.ATG.Planar
import NumHask.ATG.Spectral
import NumHask.Prelude
import NumHask.Space.Point (Point (..))
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Stable | NaiveOverflow
  deriving (Eq, Show)

data Check = Check String Bool

smoothFor :: Mutant -> Double -> NonEmpty Double -> Maybe Double
smoothFor Stable scale values = smoothMaximum scale values
smoothFor NaiveOverflow scale values = Just (scale * logBase 2 (sum (fmap (\value -> 2 ** (value / scale)) values)))

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

nearMaybe :: Double -> Maybe Double -> Bool
nearMaybe expected = maybe False (near expected)

unequalCosts, largeCosts :: NonEmpty Double
unequalCosts = 20 :| [4]
largeCosts = 10000 :| [10000]

checks :: Mutant -> [Check]
checks mutant =
  [ Check "unequal direct-sum costs match the book's stable formula" (nearMaybe (20 + 2 * logBase 2 (1 + 2 ** (-8))) (smoothFor mutant 2 unequalCosts)),
    Check "equal and zero-scale sums reduce to their exact limits" (smoothFor mutant 2 (20 :| [20]) == Just 22 && smoothFor mutant 0 unequalCosts == Just 20),
    Check "large finite costs do not overflow the smooth maximum" (nearMaybe 10002 (smoothFor mutant 2 largeCosts)),
    Check "entropy weights attain the smooth maximum" (case (entropyWeights 2 unequalCosts, smoothFor mutant 2 unequalCosts) of (Just probabilities, Just value) -> nearMaybe value (readableEntropyBound 1e-12 2 probabilities unequalCosts); _ -> False),
    Check "transport copying and detour bounds match the book" (nearMaybe 0.4 (transportBound ((Point 0 0, Point 0.1 0, 16) :| [])) && nearMaybe 1 (copyingBound (Point 0 0 :| [Point 3 4]) [Point 0 4] 2) && nearMaybe 1 (detourGain (Point 0 0) (Point 3 4) (Point 0 4))),
    Check "one heavy wire has optimal normalized cost four fifths" (case oneHeavyPlacement 2 of Just bound -> near (placementMaxCost bound) 0.8 && near (halfPerimeter (placementSides bound)) 1 && feasibleTriangle (placementSides bound) && near (3 ** (2 * 2 + 1)) 243; Nothing -> False),
    Check "two heavy wires flatten at the predicted threshold" (case (twoHeavyPlacement 1.5, twoHeavyPlacement 3) of (Just balanced, Just flat) -> near (placementMaxCost balanced) (6 / 7) && near (placementMaxCost flat) 1.5 && placementSides flat == Triangle 0.5 0.5 1 && all (feasibleTriangle . placementSides) [balanced, flat]; _ -> False),
    Check "the equilateral spectral bound separates the size-64 supply" (case smoothFor mutant 1.5 (logBase 2 63 :| [logBase 2 63, logBase 2 63]) of Just upper -> upper < 1.5 * logBase 2 64; Nothing -> False),
    Check "invalid scales dimensions and coordinates are rejected" (isNothing (smoothMaximum (-1) unequalCosts) && isNothing (entropyWeights 0 unequalCosts) && isNothing (transportBound ((Point 0 0, Point 1 0, 0) :| [])) && isNothing (detourGain (Point (0 / 0) 0) (Point 1 0) (Point 0 1)))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Stable
    ["--mutant", "naive-overflow"] -> pure NaiveOverflow
    _ -> hPutStrLn stderr "usage: example-planar-geometry [--mutant naive-overflow]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  case smoothFor mutant 2 unequalCosts of
    Just value -> printf "Unequal smooth maximum: %.12f\n" value
    Nothing -> putStrLn "Unequal smooth maximum: invalid"
  case smoothFor mutant 2 largeCosts of
    Just value -> printf "Large smooth maximum: %.6f\n" value
    Nothing -> putStrLn "Large smooth maximum: invalid"
  if all (\(Check _ ok) -> ok) results
    then putStrLn "planar geometry witnesses passed"
    else hPutStrLn stderr "planar geometry witnesses failed" >> exitFailure
