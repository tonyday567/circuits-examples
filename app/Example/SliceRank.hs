{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-slice-rank ⟜ Chapter 12 of Arithmetic Tensor Geometry.
--
-- @--mutant naive-wiring@ drops orientation grouping.
-- @--mutant free-denominators@ forgets the encoded tensor's denominator price.
-- @--mutant trace-grid@ breaks divisibility in the conjugate transfer.
-- All three mutants must fail.
module Main (main) where

import NumHask.ATG.SliceRank
import NumHask.ATG.Tensor (sharedLabel)
import NumHask.ATG.TwoError
import NumHask.Array.Fixed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | NaiveWiring | FreeDenominators | TraceGrid
  deriving (Eq, Show)

data Check = Check String Bool

largeDimension :: Integer
largeDimension = 1099511627776

boundFor :: Mutant -> Maybe SliceRankBound
boundFor NaiveWiring = naiveSliceRankBound largeDimension (1 / 18)
boundFor _ = sliceRankBound largeDimension (1 / 18)

traceFor :: Mutant -> Maybe (TwoError '[1])
traceFor mutant = conjugateTransfer 1 3 0.5 (F.array [1]) (F.array [coefficient]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4])
  where
    coefficient = case mutant of
      TraceGrid -> 1
      _ -> 4

encodedWitness :: Maybe (EncodedDiagonal 2)
encodedWitness = encodedDiagonal

validateEncoded :: Mutant -> TwoError '[2, 2, 2] -> Maybe (TwoError '[2, 2, 2])
validateEncoded FreeDenominators decomposition = twoError 0 (twoErrorDivisibleBits decomposition) (twoErrorEpsilon decomposition) (twoErrorTarget decomposition) (twoErrorApproximation decomposition) (twoErrorDivisible decomposition) (twoErrorNorm decomposition)
validateEncoded _ decomposition = Just decomposition

expectedEncoding :: F.Array '[2, 2, 2] Rational
expectedEncoding = F.array [1, 1 / 64, 16, 1 / 4, 4, 1 / 16, 64, 1]

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: Mutant -> [Check]
checks mutant =
  [ Check "Problem 12.1 forces 38 slices and loses content above t one ninth" (fmap sliceIntegerBound (boundFor mutant) == Just 38 && fmap sliceIntegerBound (sliceRankBound largeDimension (1 / 8)) == Just 1),
    Check "the exact finite real bound is 1024 divided by 27" (fmap (\bound -> sliceIntegerBound bound == 38 && near (sliceRealBound bound) (1024 / 27) && near (sliceExponent bound) (1 / 4)) (boundFor mutant) == Just True),
    Check "orientation grouping improves the wiring price and meets the planar lower bound" (case (groupedSliceCost largeDimension 38, naiveSliceCost largeDimension 38, slicePlanarBound largeDimension (1 / 18)) of (Just grouped, Just naive, Just planar) -> grouped < naive && planar <= grouped; _ -> False),
    Check "the two-error level and theorem domain are validated" (sliceErrorLevel 0 1 0 == Just 0 && sliceErrorLevel 1 99 0.001 == fmap (\rates -> normPenalty rates + denominatorPenalty rates) (errorRates 1 99 0.001) && isNothing (sliceRankBound largeDimension 1) && isNothing (sliceRankBound 0 0)),
    Check "conjugate transfer validates the sign-flipped decomposition exactly" (fmap (\result -> (twoErrorDenominatorBits result, twoErrorDivisibleBits result, twoErrorEpsilon result)) (traceFor mutant) == Just (1, 3, 0.5)),
    Check "the trace approximation divisible part and norm error have the expected values" (fmap (\result -> twoErrorApproximation result == F.array [-(15 / 2)] && twoErrorDivisible result == F.array [8] && twoErrorNorm result == F.array [1 / 2]) (traceFor mutant) == Just True),
    Check "the encoded rank-one tensor has its exact entries and denominator price" (case encodedWitness of Just encoded -> isJust (validateEncoded mutant (encodedDecomposition encoded)) && twoErrorApproximation (encodedDecomposition encoded) == expectedEncoding && twoErrorTarget (encodedDecomposition encoded) == sharedLabel && encodedBits encoded == 2 && encodedBase encoded == 4 && encodedDenominatorBits encoded == 6; Nothing -> False),
    Check "the encoded norm error matches its exact 273 over 8192 ratio" (case encodedWitness of Just encoded -> near (encodedErrorRatio encoded) (sqrt (fromRatio (273 / 8192 :: Rational))) && encodedErrorRatio encoded <= 1 / 2; Nothing -> False),
    Check "invalid dimensions grids and wiring inputs are rejected" (isNothing (encodedDiagonal @1) && isNothing (encodingBits 1) && isNothing (groupedSliceCost largeDimension 0) && isNothing (conjugateTransfer 1 3 0.5 (F.array @'[1] [1]) (F.array [1]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4])))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "naive-wiring"] -> pure NaiveWiring
    ["--mutant", "free-denominators"] -> pure FreeDenominators
    ["--mutant", "trace-grid"] -> pure TraceGrid
    _ -> hPutStrLn stderr "usage: example-slice-rank [--mutant naive-wiring|free-denominators|trace-grid]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  case boundFor mutant of
    Just bound -> printf "Slice-rank lower bound at d=2^40, t=1/18: %.12f (integer %d)\n" (sliceRealBound bound) (sliceIntegerBound bound)
    Nothing -> hPutStrLn stderr "missing slice-rank bound" >> exitFailure
  case encodedWitness of
    Just encoded -> printf "Encoded diagonal: base %d, denominator bits %d, relative error %.12f\n" (encodedBase encoded) (encodedDenominatorBits encoded) (encodedErrorRatio encoded)
    Nothing -> hPutStrLn stderr "missing encoded diagonal" >> exitFailure
  if all (\(Check _ ok) -> ok) results
    then putStrLn "slice-rank witnesses passed"
    else hPutStrLn stderr "slice-rank witnesses failed" >> exitFailure
