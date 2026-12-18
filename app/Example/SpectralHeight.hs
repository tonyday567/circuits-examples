{-# LANGUAGE RebindableSyntax #-}

-- | example-spectral-height ⟜ Beal's two frequency profiles and height offsets.
--
-- The exact identities and numerical bounds follow section 4.2 of OpenAI's
-- /Beal's conjecture and primes of order three/. @--mutant contact@ omits the
-- finite-prime scalar contacts and must fail.
module Main (main) where

import Circuit.ATG.Measurement
import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | NoContact
  deriving (Eq, Show)

data Check = Check String Bool

coverD :: Profile
coverD = fromMaybe (error "invalid D profile") (profile (Window 1 2 2 :| [Window 2 5 1]))

coverX :: Profile
coverX = fromMaybe (error "invalid X profile") (profile (Window 1 4 2 :| []))

gamma :: Double
gamma = 0.5772156649015329 + log (2 * pi)

offset :: Mutant -> Profile -> Maybe Double
offset Exact orderProfile = heightOffset gamma [2, 3] orderProfile
offset NoContact orderProfile = Just ((sameMarkForm gamma orderProfile + reflectionMajorant orderProfile) / (2 * fromRatio (profileMass orderProfile)))

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: Mutant -> ([Check], (Double, Double))
checks mutant = (witnesses, (phiD, phiX))
  where
    phiD = fromMaybe (0 / 0) (offset mutant coverD)
    phiX = fromMaybe (0 / 0) (offset mutant coverX)
    identityD = 132 * log 2 - 137 * log 3 + 90 * log 5 + 21 * log 7 - 69 * gamma
    identityX = 69 * log 2 - 7 * log 3 - 15 * log 5 - 9 * gamma
    witnesses =
      [ Check "D and X profile masses are 13/10 and 3/2" (profileMass coverD == 13 / 10 && profileMass coverX == 3 / 2),
        Check "D scalar contacts are 13/20 at two and 4/15 at three" (scalarContact 2 coverD == Just (13 / 20) && scalarContact 3 coverD == Just (4 / 15)),
        Check "X scalar contacts are one at two and 1/3 at three" (scalarContact 2 coverX == Just one && scalarContact 3 coverX == Just (1 / 3)),
        Check "compact supports have no contact at seven" (scalarContact 7 coverD == Just zero && scalarContact 7 coverX == Just zero),
        Check "isolated pivots attain their exact layer bounds" (firstPivot 4 4 == 2 && secondPivot 4 1 4 == one),
        Check "D satisfies the paper's 156 Phi logarithmic identity" (near (156 * phiD) identityD),
        Check "X satisfies the paper's 18 Phi logarithmic identity" (near (18 * phiX) identityX),
        Check "both offsets satisfy the published strict upper bounds" (phiD < -0.256040 && phiX < -0.31891)
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "contact"] -> pure NoContact
    _ -> hPutStrLn stderr "usage: example-spectral-height [--mutant contact]" >> exitFailure
  let (results, (phiD, phiX)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "D profile mass: %.6f; Phi: %.10f\n" (fromRatio (profileMass coverD) :: Double) phiD
  printf "X profile mass: %.6f; Phi: %.10f\n" (fromRatio (profileMass coverX) :: Double) phiX
  if all (\(Check _ ok) -> ok) results
    then putStrLn "spectral-height witnesses passed"
    else hPutStrLn stderr "spectral-height witnesses failed" >> exitFailure
