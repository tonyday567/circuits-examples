{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-fourier-exponent ⟜ exact Walsh circuits and rectangle prices.
module Main (main) where

import NumHask.Array.Fixed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | Butterfly
  deriving (Eq, Show)

data Check = Check String Bool

alternates :: [a] -> ([a], [a])
alternates [] = ([], [])
alternates [x] = ([x], [])
alternates (x : y : rest) = (x : xs, y : ys)
  where
    (xs, ys) = alternates rest

fftCircuit :: (Subtractive a) => Mutant -> [a] -> ([a], Int)
fftCircuit _ [] = ([], 0)
fftCircuit _ [x] = ([x], 0)
fftCircuit mutant xs = (zipWith (+) evenTransformed oddTransformed <> zipWith subtractEven evenTransformed oddTransformed, evenCost + oddCost + length xs)
  where
    (evenInput, oddInput) = alternates xs
    (evenTransformed, evenCost) = fftCircuit mutant evenInput
    (oddTransformed, oddCost) = fftCircuit mutant oddInput
    subtractEven = case mutant of
      Exact -> (-)
      Butterfly -> (+)

hadamard4 :: F.Array '[4, 4] Rational
hadamard4 =
  F.array
    [ 1,
      1,
      1,
      1,
      1,
      1,
      -1,
      -1,
      1,
      -1,
      1,
      -1,
      1,
      -1,
      -1,
      1
    ]

characterPrice :: Double -> Double -> Int -> Double
characterPrice height width order = (height + sqrt (height * height + width * width)) * logBase 2 (fromIntegral order)

permutationPrice :: Double -> Double -> Int -> Double
permutationPrice height width order = (height + width) * logBase 2 (fromIntegral order)

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: Mutant -> ([Check], (Int, Double, Double))
checks mutant = (witnesses, (gateCount, fullPrice, permPrice))
  where
    input = [1, 2, 3, 4] :: [Rational]
    (transformed, gateCount) = fftCircuit mutant input
    direct = F.mult hadamard4 (F.array @'[4, 1] input)
    fullPrice = characterPrice 1 1 4
    permPrice = permutationPrice 1 1 4
    witnesses =
      [ Check "radix-two Walsh circuit agrees with direct matrix evaluation" (transformed == toList direct && transformed == [10, -4, -2, 0]),
        Check "four-point Walsh circuit uses eight binary linear gates" (gateCount == 8),
        Check "the character table squares to four times the identity" (F.mult hadamard4 hadamard4 == fmap (4 *) F.ident),
        Check "rectangle rank limit reads log rank" (near (characterPrice 0 1 4) 2),
        Check "rectangle support limit reads log support" (near (characterPrice 1 0 4) 4),
        Check "character and permutation prices separate at unit width" (fullPrice > permPrice && near (fullPrice - permPrice) (2 * (sqrt 2 - 1)))
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "butterfly"] -> pure Butterfly
    _ -> hPutStrLn stderr "usage: example-fourier-exponent [--mutant butterfly]" >> exitFailure
  let (results, (gateCount, fullPrice, permPrice)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "finite four-point gate count: %d\n" gateCount
  printf "unit rectangle character price: %.6f\n" fullPrice
  printf "unit rectangle permutation price: %.6f\n" permPrice
  printf "asymptotic logarithmic exponent: %.1f\n" (0.5 :: Double)
  if all (\(Check _ ok) -> ok) results
    then putStrLn "finite Fourier witnesses passed"
    else hPutStrLn stderr "finite Fourier witnesses failed" >> exitFailure
