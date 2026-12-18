{-# LANGUAGE RebindableSyntax #-}

-- | example-abc ⟜ exact radicals and logarithmic qualities for coprime sums.
--
-- The symbolic threshold follows Theorem A of OpenAI's /The abc conjecture/.
-- @--mutant multiplicities@ counts repeated prime factors and must fail.
module Main (main) where

import Example.Oracle
import NumHask.ATG.Abc
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | Multiplicities
  deriving (Eq, Show)

data Check = Check String Bool

tripleRadical :: Mutant -> AbcTriple -> Integer
tripleRadical Exact triple = abcRadical triple
tripleRadical Multiplicities (AbcTriple a b c) = a * b * c

qualityFor :: Mutant -> AbcTriple -> Double
qualityFor mutant triple = logBase (fromIntegral (tripleRadical mutant triple)) (fromIntegral (abcC triple))

tripleCheck :: Mutant -> Oracles -> String -> Integer -> Integer -> Integer -> Check
tripleCheck mutant oracles name a b c = Check (name <> " triple matches exact radical and Decimal quality") $ case abcTriple a b c of
  Nothing -> False
  Just triple -> checkField "radical" (fromIntegral (tripleRadical mutant triple)) && checkField "quality" (qualityFor mutant triple)
  where
    checkField suffix actual = maybe False (near actual) (lookup (name <> "_" <> suffix) oracles)

checks :: Mutant -> Oracles -> [Check]
checks mutant oracles =
  [ tripleCheck mutant oracles "unit" 1 1 2,
    tripleCheck mutant oracles "small" 1 8 9,
    tripleCheck mutant oracles "reyssat" 2 6436341 6436343,
    tripleCheck mutant oracles "power" 1 6560 6561,
    Check "invalid abc inputs are rejected" (isNothing (abcTriple 2 4 6) && isNothing (abcTriple 1 2 4) && isNothing (radical 0)),
    Check "the effective threshold is an unevaluated six-level tower" (effectiveThreshold 1 == Just (Tower 6 2000000000000000) && effectiveThreshold (1 / 3) == Just (Tower 6 4000000000000000) && isNothing (effectiveThreshold 0)),
    Check "the Reyssat quality exceeds the elementary power witness" (qualityFor mutant (AbcTriple 2 6436341 6436343) > qualityFor mutant (AbcTriple 1 6560 6561))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "multiplicities"] -> pure Multiplicities
    _ -> hPutStrLn stderr "usage: example-abc [--mutant multiplicities]" >> exitFailure
  input <- readFile "input/abc-oracles.txt"
  case parseOracles input of
    Left message -> hPutStrLn stderr message >> exitFailure
    Right oracles -> do
      let results = checks mutant oracles
      mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
      let reyssat = AbcTriple 2 6436341 6436343
      printf "Reyssat triple: radical %d; quality %.12f\n" (tripleRadical mutant reyssat) (qualityFor mutant reyssat)
      if all (\(Check _ ok) -> ok) results
        then putStrLn "abc arithmetic witnesses passed"
        else hPutStrLn stderr "abc arithmetic witnesses failed" >> exitFailure
