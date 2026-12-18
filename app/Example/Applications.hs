{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-applications ⟜ explicit models from Chapters 14–15.
--
-- @--mutant free-inspection@ removes every station's price.
-- @--mutant erased-position@ discards the three-reader output label.
-- @--mutant log-overhead@ concedes an extra logarithmic position term.
-- All three mutants must fail.
module Main (main) where

import Data.List.NonEmpty (NonEmpty (..))
import NumHask.ATG.Abc
import NumHask.ATG.Adelic
import NumHask.ATG.Inspection
import NumHask.ATG.Position
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | FreeInspection | ErasedPosition | LogOverhead
  deriving (Eq, Show)

data Check = Check String Bool

inspectionCostFor :: Mutant -> Int -> Int -> Maybe Double
inspectionCostFor FreeInspection _ dataDimension = Just (logBase 2 (fromIntegral dataDimension))
inspectionCostFor _ inspected dataDimension = inspectionCost inspected dataDimension

positionGainFor :: Mutant -> Integer -> Maybe Double
positionGainFor ErasedPosition _ = Just 0
positionGainFor _ positions = positionGain positions

choiceFor :: Mutant -> Maybe PositionChoice
choiceFor mutant = fmap mutate (positionChoice 100)
  where
    mutate choice = case mutant of
      LogOverhead -> choice {upperOverhead = upperOverhead choice + logBase 2 (fromIntegral (positionCount choice))}
      _ -> choice

stationB, stationC :: F.Array '[2, 2] Int
stationB = F.array [1, 1, 0, 1]
stationC = F.array [1, 0, 1, 1]

abcWitness :: AbcTriple
abcWitness = fromMaybe (error "invalid abc witness") (abcTriple 3 125 128)

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: Mutant -> [Check]
checks mutant =
  [ Check "two inspection stations retain exactly the proposed word" (F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 1, 1, 0]) == 1 && F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 1, 0, 1]) == 0 && F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 2, 0, 1]) == 0),
    Check "the independent data wire must also agree" (F.index (inspectionTensor @1 @2 @Int) (S.UnsafeFins [2, 2, 1]) == 1 && F.index (inspectionTensor @1 @2 @Int) (S.UnsafeFins [2, 3, 1]) == 0),
    Check "inspection prices and straight-wire savings match the book" (inspectionCostFor mutant 4 16 == Just 10 && inspectionSaving 3 == Just 1.5 && inspectionCostFor mutant 1 2 == Just 2.5),
    Check "midpoint and tensor-power savings cross their exact thresholds" (fmap (\saving -> saving >= 0.25 / 3 && saving < 0.25 / 2) (midpointSaving 0.5) == Just True && fmap (< 0) (tensorPowerNetSaving 100 10) == Just True && fmap (> 0) (tensorPowerNetSaving 100 11) == Just True),
    Check "station blocks multiply while the identity coordinate stays inactive" (F.mult (stationBlock @2 stationB) (stationBlock @2 stationC) == stationBlock @2 (F.mult stationB stationC)),
    Check "parity relabelling is invertible and the station reads the parity" (F.mult parityMap (F.mult parityMap parityMap) == F.ident && F.index parityTensor (S.UnsafeFins [1, 1, 1]) == 1 && F.index parityTensor (S.UnsafeFins [1, 1, 0]) == 0 && F.index paritySource (S.UnsafeFins [2, 2, 1]) == 1),
    Check "every hidden-position test selects exactly its guess" (positionTest @3 0 == Just (F.array [1, 0, 0]) && positionTest @3 1 == Just (F.array [0, 1, 0]) && positionTest @3 2 == Just (F.array [0, 0, 1]) && isNothing (positionTest @3 3)),
    Check "the surviving three-reader label earns half a logarithmic bit" (positionGainFor mutant 3 == Just (0.5 * logBase 2 3) && positionGainFor mutant 65536 == Just 8 && erasedPosition @3 == F.ident),
    Check "unordered pairs have the exact shared-label size" (pairLabelSize 3 == Just 3 && pairLabelSize 4 == Just 6),
    Check "the position parameters produce a strict overhead contradiction" (fmap positionChoiceContradiction (choiceFor mutant) == Just True && fmap upperOverhead (choiceFor mutant) < Just 6 && fmap lowerOverhead (choiceFor mutant) == Just 7),
    Check "the abc margin and three-probe minimum match the arithmetic ledger" (abcRadical abcWitness == 30 && abcHeightRatio abcWitness > 0.7 && abcHeightRatio abcWitness < 0.702 && abcMargin abcWitness > 0.298 && abcMargin abcWitness < 0.3 && fmap (near (-logBase 2 72)) (placewiseMinimumNorms (1 :| [8, 9])) == Just True && all (\value -> fmap (near 0 . scalarProductSumBits) (scalarLocals value) == Just True) [1, 8, 9]),
    Check "invalid application inputs are rejected" (isNothing (inspectionCost (-1) 16) && isNothing (midpointSaving (-1)) && isNothing (positionGain 0) && isNothing (pairLabelSize (-1)) && isNothing (positionChoice 0))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "free-inspection"] -> pure FreeInspection
    ["--mutant", "erased-position"] -> pure ErasedPosition
    ["--mutant", "log-overhead"] -> pure LogOverhead
    _ -> hPutStrLn stderr "usage: example-applications [--mutant free-inspection|erased-position|log-overhead]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "Inspection cost for four bits and data dimension sixteen: %.12f\n" (fromMaybe 0 (inspectionCostFor mutant 4 16))
  printf "Position gain at m=65536: %.12f\n" (fromMaybe 0 (positionGainFor mutant 65536))
  printf "abc radical-height margin: %.12f\n" (abcMargin abcWitness)
  if all (\(Check _ ok) -> ok) results
    then putStrLn "application witnesses passed"
    else hPutStrLn stderr "application witnesses failed" >> exitFailure
