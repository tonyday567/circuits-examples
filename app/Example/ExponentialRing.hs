{-# LANGUAGE RebindableSyntax #-}

-- | example-exponential-ring ⟜ exact free-ring laws and their complex interpretation.
--
-- Terza's two relations belong to a quotient of the free exponential ring.
-- @--mutant addition@ incorrectly sends exp(x+y) to exp(x)+exp(y) and must fail.
module Main (main) where

import Circuit.ATG.ExponentialRing
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Generator = Pi | I
  deriving (Eq, Ord)

instance Show Generator where
  show Pi = "pi"
  show I = "i"

data Mutant = Exact | Addition
  deriving (Eq, Show)

data Check = Check String Bool

piSymbol, imaginary :: FreeExp Generator
piSymbol = generator Pi
imaginary = generator I

lawRight :: Mutant -> FreeExp Generator -> FreeExp Generator -> FreeExp Generator
lawRight Exact x y = exponential x * exponential y
lawRight Addition x y = exponential x + exponential y

embedInteger :: Integer -> Complex Double
embedInteger n = fromIntegral n +: zero

assignment :: Generator -> Complex Double
assignment Pi = pi +: zero
assignment I = zero +: one

complexValue :: FreeExp Generator -> Complex Double
complexValue = foldExp embedInteger exp assignment

residualZero :: Complex Double -> Bool
residualZero value = normSquared value < 1e-20

checks :: Mutant -> [Check]
checks mutant =
  [ Check "exp(x+y) equals exp(x)exp(y) by canonical equality" (exponential (piSymbol + imaginary) == lawRight mutant piSymbol imaginary),
    Check "exp(0) is one and inverse exponents cancel" (exponential (zero :: FreeExp Generator) == one && exponential piSymbol * exponential (negate piSymbol) == one),
    Check "the initial exponential tower retains distinct heights" (let e = exponential (one :: FreeExp Generator) in e * e == exponential 2 && e /= exponential 2 && exponential e /= e),
    Check "ring arithmetic combines commutative terms exactly" (piSymbol * imaginary + imaginary * piSymbol == 2 * piSymbol * imaginary),
    Check "Terza's quotient relations are nonzero in the free ring" (imaginary * imaginary + one /= zero && exponential (imaginary * piSymbol) + one /= zero),
    Check "complex interpretation satisfies both Terza relations" (residualZero (complexValue (imaginary * imaginary + one)) && residualZero (complexValue (exponential (imaginary * piSymbol) + one)))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "addition"] -> pure Addition
    _ -> hPutStrLn stderr "usage: example-exponential-ring [--mutant addition]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  putStrLn ("Free Euler expression: " <> show (exponential (imaginary * piSymbol) + one))
  printf "Complex Euler residual norm: %.3e\n" (normSquared (complexValue (exponential (imaginary * piSymbol) + one)))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "free exponential-ring witnesses passed"
    else hPutStrLn stderr "free exponential-ring witnesses failed" >> exitFailure
