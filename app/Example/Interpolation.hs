{-# LANGUAGE RebindableSyntax #-}

-- | example-interpolation ⟜ exact polynomial products and addition tensors.
--
-- Samples at 0, 1 and -1 recover the product of two linear polynomials.
-- @--mutant constant-basis@ replaces every Lagrange basis polynomial by one
-- and must fail.
module Main (main) where

import NumHask.ATG.PolyA
import NumHask.ATG.Tensor
import NumHask.Array.Fixed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

data Mutant = Exact | ConstantBasis
  deriving (Eq, Show)

data Check = Check String Bool

samples :: F.Array '[3] Rational
samples = F.array [0, 1, -1]

basisFor :: Mutant -> Maybe (F.Array '[3] (PolyA 3 Rational))
basisFor Exact = lagrangeBasisA samples
basisFor ConstantBasis = Just (fmap (const constantPolynomial) samples)

constantPolynomial :: PolyA 3 Rational
constantPolynomial = fromMaybe (error "invalid constant polynomial witness") (fromTermsA [(0, one)])

linearP, linearQ :: PolyA 2 Rational
linearP = fromMaybe (error "invalid linear P witness") (fromTermsA [(0, 1), (1, 1)])
linearQ = fromMaybe (error "invalid linear Q witness") (fromTermsA [(0, 2), (1, 3)])

evaluationMap :: F.Array '[2, 3] Rational
evaluationMap = F.array [evaluateA (monomialA degree one) point | degree <- [0, 1], point <- toList samples]

interpolationMap :: F.Array '[3] (PolyA 3 Rational) -> F.Array '[3, 3] Rational
interpolationMap basisPolynomials = F.array [coefficientA basisPolynomial degree | degree <- [0, 1, 2], basisPolynomial <- toList basisPolynomials]

additionTensor :: F.Array '[2, 2, 3] Rational
additionTensor = F.array [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]

reconstructedAddition :: Mutant -> Maybe (F.Array '[2, 2, 3] Rational)
reconstructedAddition mutant = do
  basisPolynomials <- basisFor mutant
  pure (restrict (evaluationMap :& evaluationMap :& interpolationMap basisPolynomials :& NoMaps) sharedLabel)

productInterpolation :: Maybe (PolyA 3 Rational)
productInterpolation = interpolateA samples (F.array [evaluateA linearP point * evaluateA linearQ point | point <- toList samples])

checks :: Mutant -> [Check]
checks mutant =
  [ Check "evaluation agrees with exact polynomial multiplication" (evaluateA (multiplyA linearP linearQ) 2 == evaluateA linearP 2 * evaluateA linearQ 2),
    Check "Lagrange bases match the book's 0, 1, -1 columns" (fmap (fmap termsA . toList) (basisFor mutant) == Just [[(0, 1), (2, -1)], [(1, 1 / 2), (2, 1 / 2)], [(1, (-1) / 2), (2, 1 / 2)]]),
    Check "pointwise products interpolate to every product coefficient" (fmap termsA productInterpolation == Just (termsA (multiplyA linearP linearQ))),
    Check "evaluation and interpolation maps build the addition tensor" (reconstructedAddition mutant == Just additionTensor),
    Check "repeated interpolation points are rejected" (isNothing (lagrangeBasisA (F.array [0, 0] :: F.Array '[2] Rational)))
  ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "constant-basis"] -> pure ConstantBasis
    _ -> hPutStrLn stderr "usage: example-interpolation [--mutant constant-basis]" >> exitFailure
  let results = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  putStrLn ("Product coefficients: " <> show (termsA (multiplyA linearP linearQ)))
  putStrLn ("Addition tensor entries: " <> show (toList additionTensor))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "polynomial interpolation witnesses passed"
    else hPutStrLn stderr "polynomial interpolation witnesses failed" >> exitFailure
