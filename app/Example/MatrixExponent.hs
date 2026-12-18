{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-matrix-exponent ⟜ the matrix tensor and tripod exponent.
module Main (main) where

import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)
import Prelude qualified as P

data Mutant = Exact | Euclidean
  deriving (Eq, Show)

data Check = Check String Bool

matrixTensor :: F.Array '[4, 4, 4] Int
matrixTensor = F.tabulate entry
  where
    entry s = bool zero one (j == j' && k == k' && i == i')
      where
        is = S.fromFins s
        (i, j) = S.getDimL 0 is `P.divMod` 2
        (j', k) = S.getDimL 1 is `P.divMod` 2
        (k', i') = S.getDimL 2 is `P.divMod` 2

contractProduct :: F.Array '[2, 2] Int -> F.Array '[2, 2] Int -> F.Array '[2, 2] Int
contractProduct a b = F.transpose (F.reshape @[2, 2] contracted)
  where
    withA :: F.Array '[4, 4] Int
    withA = F.prod (F.Dims @'[0]) (F.Dims @'[0]) sum (*) matrixTensor (F.reshape @'[4] a)
    contracted :: F.Array '[4] Int
    contracted = F.prod (F.Dims @'[0]) (F.Dims @'[0]) sum (*) withA (F.reshape @'[4] b)

tripodRatio :: Double
tripodRatio = 6 / (8 / 3)

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

ceilingInt :: Double -> Int
ceilingInt = fromIntegral . ceiling

checks :: Mutant -> [Check]
checks mutant =
  [ Check "matrix multiplication tensor has eight unit entries" (length (filter (== 1) (toList matrixTensor)) == 8),
    Check "tensor contraction agrees with matrix multiplication" (contractProduct a b == F.mult a b && contractProduct a b == F.array [19, 22, 43, 50]),
    Check "three unit-arm tripod distances give nine fourths" (near (selectedRatio mutant) 2.25 && near tripodRatio 2.25),
    Check "the finite n-two lower-bound numerics use nine fourths" (ceilingInt (2 ** 2.25) == 5 && ceilingInt (2 ** 2.25 / 2) == 3),
    Check "Strassen's finite two-by-two exponent is log two seven" (near (logBase 2 7) 2.807354922057604)
  ]
  where
    a = F.array [1, 2, 3, 4]
    b = F.array [5, 6, 7, 8]
    selectedRatio Exact = tripodRatio
    selectedRatio Euclidean = 2

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "euclidean"] -> pure Euclidean
    _ -> hPutStrLn stderr "usage: example-matrix-exponent [--mutant euclidean]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "three-wire cost per log n: %.6f\n" (6 :: Double)
  printf "tripod shared-label rate: %.6f\n" (8 / 3 :: Double)
  printf "matrix multiplication exponent ratio: %.6f\n" tripodRatio
  printf "finite two-by-two product lower bound: %d\n" (ceilingInt (2 ** 2.25))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "matrix exponent witnesses passed"
    else hPutStrLn stderr "matrix exponent witnesses failed" >> exitFailure
