{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-tensor-geometry ⟜ finite shared indices placed in the plane.
--
-- The example follows sections 1–4 of OpenAI's /Arithmetic tensor geometry/.
-- Axis order is X, W, Y throughout. Shared indices are generalised diagonals,
-- products group local dimensions, and restrictions apply rectangular matrices
-- independently at the type-level axis positions.
--
-- Default run ⟜ exact witnesses, including the dimension-32 little
-- Coppersmith–Winograd comparison. @--mutant unshifted@ removes the local
-- embeddings from its wire decomposition and must fail.
module Main (main) where

import Circuit.Mat (Finite (..), runMat)
import Circuit.Mat.Field (luM)
import Circuit.Mat.Harpie (fromF, matF)
import Data.List (nub, sortBy)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Ord (comparing)
import GHC.TypeNats (KnownNat, type (+))
import Harpie.Fixed qualified as F
import Harpie.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Point (Point (..), crossP)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | Unshifted
  deriving (Eq, Show)

data Check = Check String Bool

data Placement = Placement
  { siteX :: Point Double,
    siteW :: Point Double,
    siteY :: Point Double
  }

shiftEmbedding :: forall n a. (KnownNat n, KnownNat (n + 1), Additive a, Multiplicative a) => F.Array '[n + 1, n] a
shiftEmbedding = F.backpermute shifted (F.ident @[n + 1, n + 1])
  where
    shifted s = S.UnsafeFins [S.getDimL 0 is, S.getDimL 1 is + 1]
      where
        is = S.fromFins s

shiftProjection :: forall n a. (KnownNat n, KnownNat (n + 1), Additive a, Multiplicative a) => F.Array '[n, n + 1] a
shiftProjection = F.backpermute projected (F.ident @[n + 1, n + 1])
  where
    projected s = S.UnsafeFins [S.getDimL 0 is + 1, S.getDimL 1 is]
      where
        is = S.fromFins s

explicitCW :: forall d a. (S.KnownNats '[d, d, d], Additive a, Multiplicative a) => F.Array '[d, d, d] a
explicitCW = F.tabulate entry
  where
    entry s = bool zero one ((i == zero && j == k && j > zero) || (j == zero && i == k && i > zero) || (k == zero && i == j && i > zero))
      where
        is = S.fromFins s
        i = S.getDimL 0 is
        j = S.getDimL 1 is
        k = S.getDimL 2 is

cwDecomposition :: Mutant -> F.Array '[32, 32, 32] Int
cwDecomposition mutant = termX + termW + termY
  where
    basis0 = F.select (F.Dim @0) (S.fin @32 0) (F.ident @[32, 32]) :: F.Array '[32] Int
    shiftedWire =
      F.transpose $
        F.prod (F.Dims @'[1]) (F.Dims @'[1]) sum (*) (shiftEmbedding @31) $
          F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) (shiftEmbedding @31) (F.ident @[31, 31])
    wire = case mutant of
      Exact -> shiftedWire
      Unshifted -> F.ident @[32, 32]
    termX = F.expand (*) basis0 wire
    termW = F.reorder (F.Dims @'[1, 0, 2]) (F.expand (*) basis0 wire)
    termY = F.reorder (F.Dims @'[1, 2, 0]) (F.expand (*) basis0 wire)

cutX :: F.Array '[32, 32, 32] a -> F.Array '[32, 1024] a
cutX = F.reshape

cutW :: F.Array '[32, 32, 32] a -> F.Array '[32, 1024] a
cutW = F.reshape . F.reorder (F.Dims @'[1, 0, 2])

cutY :: F.Array '[32, 32, 32] a -> F.Array '[32, 1024] a
cutY = F.reshape . F.reorder (F.Dims @'[2, 0, 1])

diagonalMinor :: S.Fins '[32, 32] -> S.Fins '[32, 1024]
diagonalMinor s = S.UnsafeFins [i, 32 * j + j]
  where
    is = S.fromFins s
    i = S.getDimL 0 is
    j = S.getDimL 1 is

cwMinor :: S.Fins '[32, 32] -> S.Fins '[32, 1024]
cwMinor s = S.UnsafeFins [i, bool j 33 (j == zero)]
  where
    is = S.fromFins s
    i = S.getDimL 0 is
    j = S.getDimL 1 is

fullRank :: forall n. (KnownNat n) => F.Array '[n, n] Double -> Bool
fullRank a = zero `notElem` F.diag u
  where
    (_, _, u) = luM a

cutHasFullRank :: (S.Fins '[32, 32] -> S.Fins '[32, 1024]) -> F.Array '[32, 1024] Int -> Bool
cutHasFullRank minor = fullRank . fmap fromIntegral . F.backpermute minor

placement :: Placement
placement = Placement (Point 0 0) (Point 0.5 (sqrt 3 / 2)) (Point 1 0)

triangleReaders :: Placement -> NonEmpty (Point Double)
triangleReaders p = siteX p :| [siteW p, siteY p]

xyReaders :: Placement -> NonEmpty (Point Double)
xyReaders p = siteX p :| [siteY p]

ywReaders :: Placement -> NonEmpty (Point Double)
ywReaders p = siteY p :| [siteW p]

factors :: Placement -> [(NonEmpty (Point Double), Int)]
factors p = [(xyReaders p, 2), (ywReaders p, 4)]

sharedCost :: NonEmpty (Point Double) -> Int -> Double
sharedCost readers d = halfPerimeter readers * logBase 2 (fromIntegral d)

networkCost :: [(NonEmpty (Point Double), Int)] -> Double
networkCost = sum . map (uncurry sharedCost)

halfPerimeter :: NonEmpty (Point Double) -> Double
halfPerimeter readers =
  case convexHull readers of
    [] -> 0
    [_] -> 0
    [a, b] -> magnitude (b - a)
    hull -> sum (zipWith (\a b -> magnitude (b - a)) hull (rotate hull)) / 2

rotate :: [a] -> [a]
rotate [] = []
rotate (x : xs) = xs ++ [x]

convexHull :: NonEmpty (Point Double) -> [Point Double]
convexHull readers
  | length unique <= 1 = unique
  | otherwise = dropLast (build unique) ++ dropLast (build (reverse unique))
  where
    unique = nub (sortBy (comparing (\(Point x y) -> (x, y))) (toList readers))
    build = foldl' add []
    add hull p =
      case hull of
        q : r : rest
          | crossP (q - r) (p - q) <= 0 -> add (r : rest) p
        _ -> p : hull
    dropLast [] = []
    dropLast [_] = []
    dropLast (x : xs) = x : dropLast xs

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: Mutant -> ([Check], (Double, Double))
checks mutant = (witnesses, (targetCost, decompositionBound))
  where
    binary = F.ident @[2, 2] :: F.Array '[2, 2] Int
    binaryMatrix = F.reshape @[2, 2] binary
    matBinary = matF @2 @2 (\i j -> if i == j then 1 else 0)
    matAgreement = all agree ((,) <$> universe <*> universe)
      where
        agree (i, j) = F.index binaryMatrix (S.UnsafeFins [S.fromFin (fromF i), S.fromFin (fromF j)]) == runMat matBinary i j
    triangle = F.ident @[2, 2, 2] :: F.Array '[2, 2, 2] Int
    triangleValues = toList triangle
    localX = F.array @'[2] [2, 3] :: F.Array '[2] Int
    localW = F.array @'[2] [5, 7] :: F.Array '[2] Int
    localY = F.array @'[2] [11, 13] :: F.Array '[2] Int
    local = F.expand (*) (F.expand (*) localX localW) localY
    contracted = F.fromScalar (F.contract (F.Dims @'[0, 1, 2]) sum (F.zipWith (*) triangle local))
    factorTensor =
      F.reshape @[2, 4, 8] $
        F.reorder (F.Dims @'[0, 2, 1, 3]) $
          F.expand (*) (F.ident @[2, 2]) (F.ident @[4, 4]) ::
        F.Array '[2, 4, 8] Int
    factorCut = F.reshape @[8, 8] factorTensor
    factorHasFullRank = fullRank (fmap fromIntegral factorCut)
    crossingDimension = S.sizeOf @'[2, 4]
    wire = F.ident @[3, 3] :: F.Array '[3, 3] Int
    shifted =
      F.transpose $
        F.prod (F.Dims @'[1]) (F.Dims @'[1]) sum (*) (shiftEmbedding @3) $
          F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) (shiftEmbedding @3) wire
    recovered =
      F.transpose $
        F.prod (F.Dims @'[1]) (F.Dims @'[1]) sum (*) (shiftProjection @3) $
          F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) (shiftProjection @3) shifted
    shiftedMinor = F.backpermute @[3, 3] minor shifted
      where
        minor s = S.UnsafeFins [S.getDimL 0 (S.fromFins s) + 1, S.getDimL 1 (S.fromFins s) + 1]
    shiftedHasRank3 = fullRank (fmap fromIntegral shiftedMinor)
    target = F.ident @[32, 32, 32] :: F.Array '[32, 32, 32] Int
    cw = explicitCW @32 :: F.Array '[32, 32, 32] Int
    reconstructed = cwDecomposition mutant
    targetCuts = [cutX target, cutW target, cutY target]
    cwCuts = [cutX cw, cutW cw, cutY cw]
    targetRanks = cutHasFullRank diagonalMinor <$> targetCuts
    cwRanks = cutHasFullRank cwMinor <$> cwCuts
    targetCost = sharedCost (triangleReaders placement) 32
    decompositionBound = logBase 2 31 + 1.5 * logBase 2 3
    scaled = Placement (siteX placement |* 2) (siteW placement |* 2) (siteY placement |* 2)
    witnesses =
      [ Check "binary diagonal flattens to identity" (binaryMatrix == F.array @[2, 2] [1, 0, 0, 1]),
        Check "binary identity agrees with Circuit.Mat" matAgreement,
        Check "triangle diagonal has exactly two unit entries" (length (filter (== 1) triangleValues) == 2 && all (`elem` [0, 1]) triangleValues),
        Check "unit triangle cost is 3/2" (near (sharedCost (triangleReaders placement) 2) 1.5),
        Check ("shared-index local contraction is exact: " ++ show contracted) (contracted == 383),
        Check "shared-index costs add" (near (networkCost (factors placement)) 3),
        Check "dilation scales shared-index cost" (near (networkCost (factors scaled)) 6),
        Check ("cut rank multiplies crossing dimensions: " ++ show crossingDimension) (factorHasFullRank && crossingDimension == 8),
        Check "shifted wire has reduced rank" shiftedHasRank3,
        Check "embedding then left inverse recovers wire" (recovered == wire),
        Check "three restricted wires reconstruct little CW" (reconstructed == cw),
        Check "little CW and diagonal share every cut rank" (targetRanks == replicate 3 True && cwRanks == targetRanks),
        Check "CW wire bound is below diagonal cost at dimension 32" (decompositionBound < targetCost)
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "unshifted"] -> pure Unshifted
    _ -> hPutStrLn stderr "usage: example-tensor-geometry [--mutant unshifted]" >> exitFailure
  let (results, (targetCost, decompositionBound)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") ++ name)) results
  printf "triangle target cost at dimension 32: %.6f\n" targetCost
  printf "three-wire decomposition bound: %.6f\n" decompositionBound
  if all (\(Check _ ok) -> ok) results
    then putStrLn "tensor geometry witnesses passed"
    else hPutStrLn stderr "tensor geometry witnesses failed" >> exitFailure
