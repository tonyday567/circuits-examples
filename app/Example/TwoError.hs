{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-two-error ⟜ exact dyadic errors and arithmetic rank bounds.
--
-- @--mutant free-denominators@ removes the denominator price from Chapter 8's
-- bound and must fail.
module Main (main) where

import NumHask.ATG.Rank
import NumHask.ATG.TwoError
import NumHask.Array.Fixed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | FreeDenominators
  deriving (Eq, Show)

data Check = Check String Bool

scalarTarget, scalarApproximation, scalarDivisible, scalarNorm :: F.Array '[1] Rational
scalarTarget = F.array [1]
scalarApproximation = F.array [(-27) / 4]
scalarDivisible = F.array [8]
scalarNorm = F.array [(-1) / 4]

impostor :: TwoError '[4, 4]
impostor = fromMaybe (error "invalid rank-one impostor") (rankOneImpostor @4 3)

expectedImpostor :: F.Array '[4, 4] Rational
expectedImpostor = F.expand (*) rows columns
  where
    rows = F.array @'[4] [1, 8, 64, 512]
    columns = F.array @'[4] [1, 1 / 8, 1 / 64, 1 / 512]

modTwoTarget, modTwoApproximation :: F.Array '[3, 3] Rational
modTwoTarget = F.ident
modTwoApproximation = F.array [1, 2, 0, 0, 1, 2, 0, 0, 1]

modTwo :: Maybe (TwoError '[3, 3])
modTwo = twoError 0 1 0 modTwoTarget modTwoApproximation (modTwoTarget - modTwoApproximation) zero

boundsFor :: Mutant -> Maybe RankBound
boundsFor mutant = rankBound 100 denominatorBits 9 0.1
  where
    denominatorBits = case mutant of
      Exact -> 1
      FreeDenominators -> 0

checks :: Mutant -> [Check]
checks mutant =
  [ Check "the book's scalar two-error decomposition is exact" (fmap (\result -> (twoErrorDenominatorBits result, twoErrorDivisibleBits result, twoErrorEpsilon result)) (twoError 2 3 0.25 scalarTarget scalarApproximation scalarDivisible scalarNorm) == Just (2, 3, 0.25)),
    Check "grid and norm violations are rejected" (isNothing (twoError 1 3 0.25 scalarTarget scalarApproximation scalarDivisible scalarNorm) && isNothing (twoError 2 3 0.01 scalarTarget scalarApproximation scalarDivisible scalarNorm)),
    Check "the identity impostor is the expected exact outer product" (twoErrorApproximation impostor == expectedImpostor && twoErrorTarget impostor == F.ident && twoErrorDenominatorBits impostor == 9 && twoErrorEpsilon impostor < 1 / 7),
    Check "the numerical rank bounds are 99 before and 88 after divisibility" (boundsFor mutant == Just (RankBound 99 88)),
    Check "the approximation formula rounds only after applying the real bound" (rankBound 3 0 1 0.5 == Just (RankBound 3 1)),
    Check "an integer matrix equal to the identity mod two retains full rank" (fmap (const (fullRank modTwoApproximation && rankBound 3 0 1 0 == Just (RankBound 3 3))) modTwo == Just True),
    Check "invalid rank-bound parameters are rejected" (isNothing (rankBound (-1) 1 9 0.1) && isNothing (rankBound 100 1 0 0.1) && isNothing (rankBound 100 1 9 1))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "free-denominators"] -> pure FreeDenominators
    _ -> hPutStrLn stderr "usage: example-two-error [--mutant free-denominators]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "Rank-one impostor denominator bits: %d\n" (twoErrorDenominatorBits impostor)
  printf "Rank-one impostor relative error: %.12f\n" (twoErrorEpsilon impostor)
  putStrLn ("Chapter 8 numerical bounds: " <> show (boundsFor mutant))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "two-error witnesses passed"
    else hPutStrLn stderr "two-error witnesses failed" >> exitFailure
