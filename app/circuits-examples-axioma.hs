{-# LANGUAGE ForeignFunctionInterface #-}

module Main (main) where

import Data.Bits (shiftR)
import Foreign.C.String (CString, withCString)
import Foreign.C.Types (CInt (..))
import System.Exit (exitFailure)

foreign import ccall unsafe "system" c_system :: CString -> IO CInt

data Expect = Success | Failure
  deriving (Eq, Show)

data Oracle = Oracle
  { executable :: String,
    arguments :: String,
    expectation :: Expect
  }

oracle :: String -> String -> Expect -> Oracle
oracle = Oracle

oracles :: [Oracle]
oracles =
  [ oracle "example-bus-browser" "--self-test" Success,
    oracle "example-words" "" Success,
    oracle "example-meter" "" Success,
    oracle "example-count" "--shape left" Success,
    oracle "example-count" "--shape tree" Success,
    oracle "example-count" "--shape shard" Success,
    oracle "example-count" "--shape left --mutant union" Failure,
    oracle "example-count" "--shape shard --mutant keyshard" Failure,
    oracle "example-rle" "" Success,
    oracle "example-rle" "--mutant noclose" Failure,
    oracle "example-rle" "--mutant le" Failure,
    oracle "example-rle" "--mutant twice" Failure,
    oracle "example-divmod" "" Success,
    oracle "example-divmod" "--mutant transposed" Failure,
    oracle "example-divmod" "--mutant le" Failure,
    oracle "example-reach" "" Success,
    oracle "example-reach" "--mutant 6" Failure,
    oracle "example-tensor-geometry" "" Success,
    oracle "example-tensor-geometry" "--mutant unshifted" Failure,
    oracle "example-interpolation" "" Success,
    oracle "example-interpolation" "--mutant constant-basis" Failure,
    oracle "example-planar-geometry" "" Success,
    oracle "example-planar-geometry" "--mutant naive-overflow" Failure,
    oracle "example-two-error" "" Success,
    oracle "example-two-error" "--mutant free-denominators" Failure,
    oracle "example-arithmetic-transfer" "" Success,
    oracle "example-arithmetic-transfer" "--mutant floor-multiple" Failure,
    oracle "example-arithmetic-transfer" "--mutant entry-rounding" Failure,
    oracle "example-slice-rank" "" Success,
    oracle "example-slice-rank" "--mutant naive-wiring" Failure,
    oracle "example-slice-rank" "--mutant free-denominators" Failure,
    oracle "example-slice-rank" "--mutant trace-grid" Failure,
    oracle "example-applications" "" Success,
    oracle "example-applications" "--mutant free-inspection" Failure,
    oracle "example-applications" "--mutant erased-position" Failure,
    oracle "example-applications" "--mutant log-overhead" Failure,
    oracle "example-value" "" Success,
    oracle "example-value" "--mutant pooled-digits" Failure,
    oracle "example-value" "--mutant free-copies" Failure,
    oracle "example-value" "--mutant reduced-labels" Failure,
    oracle "example-filtration" "" Success,
    oracle "example-filtration" "--mutant uncapped-order" Failure,
    oracle "example-filtration" "--mutant free-orbit" Failure,
    oracle "example-filtration" "--mutant short-grid" Failure,
    oracle "example-tensor-functionals" "" Success,
    oracle "example-tensor-functionals" "--mutant uniform" Failure,
    oracle "example-tensor-functionals" "--mutant vertex" Failure,
    oracle "example-adelic" "" Success,
    oracle "example-adelic" "--mutant mod-rank" Failure,
    oracle "example-adelic" "--mutant linear-gamma" Failure,
    oracle "example-abc" "" Success,
    oracle "example-abc" "--mutant multiplicities" Failure,
    oracle "example-exponential-ring" "" Success,
    oracle "example-exponential-ring" "--mutant addition" Failure,
    oracle "example-asymptotic-restriction" "" Success,
    oracle "example-beal" "" Success,
    oracle "example-beal" "--mutant gcd" Failure,
    oracle "example-spectral-height" "" Success,
    oracle "example-spectral-height" "--mutant contact" Failure,
    oracle "example-euclidean-crossing" "" Success,
    oracle "example-euclidean-crossing" "--mutant noreverse" Failure,
    oracle "example-fourier-exponent" "" Success,
    oracle "example-fourier-exponent" "--mutant butterfly" Failure,
    oracle "example-matrix-exponent" "" Success,
    oracle "example-matrix-exponent" "--mutant euclidean" Failure,
    oracle "example-tape-multiplication" "" Success,
    oracle "example-tape-multiplication" "--mutant carry" Failure,
    oracle "example-kleene-recursion" "" Success,
    oracle "example-kleene-recursion" "--mutant external" Failure,
    oracle "example-succinct-cook-levin" "" Success,
    oracle "example-succinct-cook-levin" "--mutant unsorted" Failure,
    oracle "example-count-law" "" Success,
    oracle "example-count-law" "--mutant union" Failure,
    oracle "example-count-law" "--mutant keyshard" Failure
  ]

commandFor :: Oracle -> String
commandFor o = "\"$(cabal list-bin " <> executable o <> ")\" " <> arguments o

runOracle :: Oracle -> IO Bool
runOracle o = do
  let command = commandFor o
  putStrLn ("RUN " <> command)
  status <- withCString command c_system
  let code = if status == 0 then 0 else fromIntegral (status `shiftR` 8) :: Int
      ok = if expectation o == Success then code == 0 else code /= 0
  putStrLn ((if ok then "PASS " else "FAIL ") <> executable o <> " " <> arguments o <> " · exit " <> show code <> " · expected " <> show (expectation o))
  pure ok

main :: IO ()
main = do
  results <- mapM runOracle oracles
  let failures = length (filter not results)
  if failures == 0
    then putStrLn ("🟢 " <> show (length oracles) <> " oracle commands behaved as expected")
    else putStrLn ("🔴 " <> show failures <> " oracle commands contradicted their expectation") >> exitFailure
