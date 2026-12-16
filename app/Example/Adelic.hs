{-# LANGUAGE RebindableSyntax #-}

-- | Scalar product-formula and diagonal adelic witnesses over Q.
module Main (main) where

import Circuit.Spectrum.Adelic
import Data.List.NonEmpty (NonEmpty)
import Data.Maybe (isNothing)
import Example.Oracle
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | ModRank
  deriving (Eq, Show)

data Check = Check String Bool

localAt :: Place -> NonEmpty ScalarLocal -> Maybe Double
localAt place = fmap scalarLogNorm . find ((== place) . scalarPlace) . toList

diagonalView :: Mutant -> Integer -> Int -> Double -> Maybe DiagonalAdelic
diagonalView mutant p m lambda = fmap mutate (diagonalAdelic p m lambda)
  where
    mutate diagonal = case mutant of
      Exact -> diagonal
      ModRank -> diagonal {diagonalLocalLog = 0, diagonalGap = diagonalGeometricLog diagonal}

scalarCheck :: Oracles -> Check
scalarCheck oracles = Check "rational scalar local values and product formula match Decimal" $ case scalarRatioLocals 224 9 of
  Nothing -> False
  Just locals ->
    scalarProductSum locals `near` 0
      && scalarProductSum (scaleScalarLocals 2.5 locals) `near` 0
      && checkLocal "scalar_224_9_infinity" Infinity locals
      && checkLocal "scalar_224_9_2" (Finite 2) locals
      && checkLocal "scalar_224_9_3" (Finite 3) locals
      && checkLocal "scalar_224_9_7" (Finite 7) locals
  where
    checkLocal key place locals = case (lookup key oracles, localAt place locals) of
      (Just expected, Just actual) -> near actual expected
      _ -> False

diagonalCheck :: Mutant -> Oracles -> Integer -> Int -> Double -> String -> Check
diagonalCheck mutant oracles p m lambda scaleKey = Check ("diag(1,p^m) local gap and height at " <> key) $ case diagonalView mutant p m lambda of
  Nothing -> False
  Just diagonal ->
    all checkField
      [ ("local", diagonalLocalLog diagonal),
        ("gap", diagonalGap diagonal),
        ("height", diagonalHeight diagonal),
        ("bound", diagonalHeightBound diagonal)
      ]
      && diagonalGap diagonal >= 0
      && diagonalGap diagonal <= diagonalHeightBound diagonal + 1e-12
  where
    key = "diag_" <> show p <> "_" <> show m <> "_" <> scaleKey
    checkField (suffix, actual) = maybe False (near actual) (lookup (key <> "_" <> suffix) oracles)

checks :: Mutant -> Oracles -> [Check]
checks mutant oracles =
  [ scalarCheck oracles,
    diagonalCheck mutant oracles 2 1 1 "1",
    diagonalCheck mutant oracles 2 5 1 "1",
    diagonalCheck mutant oracles 3 2 0.5 "0.5",
    diagonalCheck mutant oracles 3 4 2 "2",
    diagonalCheck mutant oracles 5 3 0.25 "0.25",
    Check "the diagonal p-adic gap increases with m" (case (diagonalView mutant 2 1 1, diagonalView mutant 2 5 1) of (Just small, Just large) -> diagonalGap large > diagonalGap small; _ -> False),
    Check "invalid scalar and diagonal inputs are rejected" (isNothing (scalarRatioLocals 0 1) && isNothing (scalarRatioLocals 1 0) && isNothing (diagonalAdelic 4 1 1) && isNothing (diagonalAdelic 2 (-1) 1) && isNothing (diagonalAdelic 2 1 0))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "mod-rank"] -> pure ModRank
    _ -> hPutStrLn stderr "usage: example-adelic [--mutant mod-rank]" >> exitFailure
  input <- readFile "input/adelic-oracles.txt"
  case parseOracles input of
    Left message -> hPutStrLn stderr message >> exitFailure
    Right oracles -> do
      let results = checks mutant oracles
      mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
      case diagonalView mutant 2 5 1 of
        Just diagonal -> printf "diag(1,2^5): local %.12f gap %.12f height %.12f\n" (diagonalLocalLog diagonal) (diagonalGap diagonal) (diagonalHeight diagonal)
        Nothing -> hPutStrLn stderr "missing diagonal witness" >> exitFailure
      if all (\(Check _ ok) -> ok) results
        then putStrLn "adelic witnesses passed"
        else hPutStrLn stderr "adelic witnesses failed" >> exitFailure
