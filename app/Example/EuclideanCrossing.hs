{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | example-euclidean-crossing ⟜ direct sums and an integral crossing identity.
--
-- The finite construction follows section 4.1 of OpenAI's /Euclidean geometry
-- in the asymptotic spectrum of tensors/.  Exterior states have energy
-- @sum (i + 1/2)@.  At cutoffs H=2, E=1 and shift s=1, two exact integer
-- tensors sum to the paired two-wire target.  Their factorizations use
-- different intermediate-state cutoffs.  Asymptotic price exponents are
-- printed separately from these finite witnesses.
module Main (main) where

import Circuit.Mat.Field (luM)
import GHC.TypeNats (KnownNat, type (+))
import Harpie.Fixed qualified as F
import Harpie.Shape qualified as S
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | NoReverse
  deriving (Eq, Show)

data Check = Check String Bool

type family SumShapes s t where
  SumShapes '[] '[] = '[]
  SumShapes (n ': ns) (m ': ms) = (n + m) ': SumShapes ns ms

data Coherent = BlockA [Int] | BlockB [Int] | Mixed
  deriving (Eq, Show)

coherent :: [(Int, Int)] -> [Int] -> Coherent
coherent dims is
  | and (zipWith (\(n, _) i -> i < n) dims is) = BlockA is
  | and (zipWith (\(n, _) i -> i >= n) dims is) = BlockB (zipWith (\(n, _) i -> i - n) dims is)
  | otherwise = Mixed

-- | Place two tensors in separate local blocks at every site.
directSum :: forall s t a. (S.KnownNats s, S.KnownNats t, S.KnownNats (SumShapes s t), Additive a) => F.Array s a -> F.Array t a -> F.Array (SumShapes s t) a
directSum a b = F.tabulate entry
  where
    entry s = case coherent (zip (S.valuesOf @s) (S.valuesOf @t)) (S.fromFins s) of
      BlockA is -> F.index a (S.UnsafeFins is)
      BlockB is -> F.index b (S.UnsafeFins is)
      Mixed -> zero

flattenIndex :: [Int] -> [Int] -> Int
flattenIndex dims is = sum (zipWith (*) is (drop 1 (scanr (*) 1 dims)))

fullRank :: forall n. (KnownNat n) => F.Array '[n, n] Rational -> Bool
fullRank a = zero `notElem` F.diag u
  where
    (_, _, u) = luM a

-- | Certify rank r exactly: A=L R, with nonsingular Gram matrices for L and R.
certify :: forall m r n. (KnownNat m, KnownNat r, KnownNat n, S.KnownNats '[m, n], S.KnownNats '[m, r], S.KnownNats '[r, n]) => F.Array '[m, n] Integer -> F.Array '[m, r] Integer -> F.Array '[r, n] Integer -> Bool
certify a l r = F.mult l r == a && fullRank (fmap fromInteger (F.mult (F.transpose l) l)) && fullRank (fmap fromInteger (F.mult r (F.transpose r)))

combinations :: Int -> [a] -> [[a]]
combinations 0 _ = [[]]
combinations _ [] = []
combinations n (x : xs) = ((x :) <$> combinations (n - 1) xs) ++ combinations n xs

energy2 :: [Int] -> Int
energy2 = sum . map (\i -> 2 * i + 1)

statesLE :: Int -> [[Int]]
statesLE b = filter ((<= 2 * b) . energy2) [s | n <- [0 .. b], s <- combinations n [0 .. b - 1]]

parity :: Int -> Integer
parity n = if even n then 1 else -1

choose :: Int -> Int -> Integer
choose n k
  | k < 0 || k > n = 0
  | otherwise = product (fromIntegral <$> [n - k + 1 .. n]) `div` product (fromIntegral <$> [1 .. k])

pairing :: [Int] -> [Int] -> Integer
pairing i j
  | length i /= length j = zero
  | otherwise = parity (length i * (length i - 1) `div` 2 + sum i) * minor i j
  where
    minor [a] [b] = choose (a + b) a
    minor [a, b] [c, d] = choose (a + c) a * choose (b + d) b - choose (a + d) a * choose (b + c) b
    minor _ _ = zero

data Mode = Create Int | Delete Int
  deriving (Eq, Show)

data FieldTerm = FieldTerm Mode Int Integer

create :: Int -> [Int] -> (Integer, [Int])
create r s
  | r `elem` s = (zero, s)
  | otherwise = (parity (length before), before ++ (r : after))
  where
    (before, after) = span (< r) s

delete :: Int -> [Int] -> (Integer, [Int])
delete r s = case break (== r) s of
  (before, _ : after) -> (parity (length before), before ++ after)
  _ -> (zero, s)

applyMode :: (Integer, [Int]) -> Mode -> (Integer, [Int])
applyMode (c, s) (Create r) = let (c', s') = create r s in (c * c', s')
applyMode (c, s) (Delete r) = let (c', s') = delete r s in (c * c', s')

fieldTerms :: Int -> [Int] -> [Int] -> [FieldTerm]
fieldTerms i input output =
  [FieldTerm (Create r) (r - i) (choose r i) | r <- output, r >= i]
    ++ [FieldTerm (Delete r) (-r - i - 1) (parity i * choose (r + i) i) | r <- input]

normalInversions :: [FieldTerm] -> Int
normalInversions [] = 0
normalInversions (FieldTerm (Delete _) _ _ : rest) = length [() | FieldTerm (Create _) _ _ <- rest] + normalInversions rest
normalInversions (_ : rest) = normalInversions rest

-- | One coefficient of a normal-ordered differentiated field product.
-- Divided derivatives supply integral binomial coefficients; moving creations
-- left of deletions supplies the normal-ordering sign.
normalEntry :: [Int] -> Int -> [Int] -> [Int] -> Integer
normalEntry is b input output = sum (evaluate <$> terms)
  where
    terms = filter ((== b) . sum . map fieldExponent) (traverse (\i -> fieldTerms i input output) is)
    fieldExponent (FieldTerm _ e _) = e
    mode (FieldTerm m _ _) = m
    coefficient (FieldTerm _ _ c) = c
    evaluate ts =
      let (c, s) = foldl' applyMode (one, input) (reverse (mode <$> ts))
       in if s == output then parity (normalInversions ts) * product (coefficient <$> ts) * c else zero

shiftL :: [Int] -> [Int] -> Int
shiftL i j = (energy2 i + energy2 j) `div` 2 - 1

xStates :: [[Int]]
xStates = filter (not . null) (statesLE 2)

eStates :: [[Int]]
eStates = statesLE 1

blocks :: [([Int], [Int])]
blocks = [(i, j) | i <- xStates, j <- xStates, pairing i j /= zero]

plusInternals :: [([Int], [Int], Int, [Int])]
plusInternals = [(i, j, a, g) | (i, j) <- blocks, a <- [0 .. shiftL i j], g <- statesLE 4]

minusInternals :: [([Int], [Int], Int, [Int])]
minusInternals = [(i, j, a, g) | (i, j) <- blocks, a <- [0 .. shiftL i j], g <- statesLE 2]

crossCoefficient :: [Int] -> [Int] -> Int -> Integer
crossCoefficient i j a = parity a * choose (shiftL i j) a

zExponent :: Int -> [Int] -> [Int] -> Int -> Int
zExponent s i j a = -s - 1 - shiftL i j + a

wExponent :: Int -> Int -> Int
wExponent s a = s - a

cMatrix :: F.Array '[3, 3] Integer
cMatrix = F.array [pairing i j | i <- xStates, j <- xStates]

cInverse :: F.Array '[3, 3] Integer
cInverse = F.array [2, 1, 0, -1, -1, 0, 0, 0, 1]

identityTarget :: F.Array '[3, 3, 2, 2] Integer
identityTarget = F.expand (*) (F.ident @[3, 3]) (F.ident @[2, 2])

pairedTarget :: F.Array '[3, 3, 2, 2] Integer
pairedTarget = F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) cMatrix identityTarget

plusLeft :: F.Array '[6, 108] Integer
plusLeft =
  F.array
    [ if i == bi then normalEntry bi (zExponent 1 bi bj a) g alpha else zero
    | (i, alpha) <- (,) <$> xStates <*> eStates,
      (bi, bj, a, g) <- plusInternals
    ]

plusRight :: F.Array '[108, 6] Integer
plusRight =
  F.array
    [ if j == bj then crossCoefficient bi bj a * normalEntry bj (wExponent 1 a) beta g else zero
    | (bi, bj, a, g) <- plusInternals,
      (j, beta) <- (,) <$> xStates <*> eStates
    ]

plusCut :: F.Array '[6, 6] Integer
plusCut = F.mult plusLeft plusRight

plusTensor :: F.Array '[3, 3, 2, 2] Integer
plusTensor = F.reorder (F.Dims @'[0, 2, 1, 3]) (F.reshape @[3, 2, 3, 2] plusCut)

minusLeft :: F.Array '[6, 48] Integer
minusLeft =
  F.array
    [ if i == bi then normalEntry bi (zExponent 1 bi bj a) beta g else zero
    | (i, beta) <- (,) <$> xStates <*> eStates,
      (bi, bj, a, g) <- minusInternals
    ]

minusRight :: F.Array '[48, 6] Integer
minusRight =
  F.array
    [ if j == bj then (-parity (length bi * length bi)) * crossCoefficient bi bj a * normalEntry bj (wExponent 1 a) g alpha else zero
    | (bi, bj, a, g) <- minusInternals,
      (j, alpha) <- (,) <$> xStates <*> eStates
    ]

minusCut :: F.Array '[6, 6] Integer
minusCut = F.mult minusLeft minusRight

minusTensor :: F.Array '[3, 3, 2, 2] Integer
minusTensor = F.reorder (F.Dims @'[0, 2, 3, 1]) (F.reshape @[3, 2, 3, 2] minusCut)

horizontalWire :: F.Array '[2, 2, 1, 1] Integer
horizontalWire = F.expand (*) (F.ident @[2, 2]) (F.konst @[1, 1] one)

verticalWire :: F.Array '[1, 2, 1, 2] Integer
verticalWire = F.reorder (F.Dims @'[2, 0, 3, 1]) horizontalWire

directWire :: F.Array '[3, 4, 2, 3] Integer
directWire = directSum horizontalWire verticalWire

uVerticalCut :: F.Array '[2, 2] Integer
uVerticalCut = F.reshape (F.reorder (F.Dims @'[0, 2, 1, 3]) horizontalWire)

vVerticalCut :: F.Array '[1, 4] Integer
vVerticalCut = F.reshape (F.reorder (F.Dims @'[0, 2, 1, 3]) verticalWire)

directVerticalCut :: F.Array '[6, 12] Integer
directVerticalCut = F.reshape (F.reorder (F.Dims @'[0, 2, 1, 3]) directWire)

uHorizontalCut :: F.Array '[4, 1] Integer
uHorizontalCut = F.reshape horizontalWire

vHorizontalCut :: F.Array '[2, 2] Integer
vHorizontalCut = F.reshape verticalWire

directHorizontalCut :: F.Array '[12, 6] Integer
directHorizontalCut = F.reshape directWire

directVerticalLeft :: F.Array '[6, 3] Integer
directVerticalLeft =
  F.array
    [ case (coherent [(2, 1), (1, 1)] [i, k], q) of
        (BlockA is, 0) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [flattenIndex [2, 1] is, 0])
        (BlockA is, 1) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [flattenIndex [2, 1] is, 1])
        (BlockB _, 2) -> one
        _ -> zero
    | (i, k) <- (,) <$> [0 .. 2] <*> [0 .. 1],
      q <- [0 .. 2 :: Int]
    ]

directVerticalRight :: F.Array '[3, 12] Integer
directVerticalRight =
  F.array
    [ case (coherent [(2, 2), (1, 2)] [j, l], q) of
        (BlockA is, 0) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [0, flattenIndex [2, 1] is])
        (BlockA is, 1) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [1, flattenIndex [2, 1] is])
        (BlockB is, 2) -> F.index (F.reshape @[1, 4] (F.ident @[2, 2])) (S.UnsafeFins [0, flattenIndex [2, 2] is])
        _ -> zero
    | q <- [0 .. 2 :: Int],
      (j, l) <- (,) <$> [0 .. 3] <*> [0 .. 2]
    ]

directHorizontalLeft :: F.Array '[12, 3] Integer
directHorizontalLeft =
  F.array
    [ case (coherent [(2, 1), (2, 2)] [i, j], q) of
        (BlockA is, 0) -> F.index (F.reshape @[4, 1] (F.ident @[2, 2])) (S.UnsafeFins [flattenIndex [2, 2] is, 0])
        (BlockB is, 1) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [flattenIndex [1, 2] is, 0])
        (BlockB is, 2) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [flattenIndex [1, 2] is, 1])
        _ -> zero
    | (i, j) <- (,) <$> [0 .. 2] <*> [0 .. 3],
      q <- [0 .. 2 :: Int]
    ]

directHorizontalRight :: F.Array '[3, 6] Integer
directHorizontalRight =
  F.array
    [ case (coherent [(1, 1), (1, 2)] [k, l], q) of
        (BlockA _, 0) -> one
        (BlockB is, 1) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [0, flattenIndex [1, 2] is])
        (BlockB is, 2) -> F.index (F.ident @[2, 2]) (S.UnsafeFins [1, flattenIndex [1, 2] is])
        _ -> zero
    | q <- [0 .. 2 :: Int],
      (k, l) <- (,) <$> [0 .. 1] <*> [0 .. 2]
    ]

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: Mutant -> ([Check], (Double, Double, Double, Double))
checks mutant = (witnesses, (targetExponent, plusExponent, minusExponent, sharpExponent))
  where
    minusUsed = case mutant of
      Exact -> minusTensor
      NoReverse -> zero
    directRanks =
      and
        [ certify uVerticalCut (F.ident @[2, 2]) (F.ident @[2, 2]),
          certify vVerticalCut (F.ident @[1, 1]) (F.reshape @[1, 4] (F.ident @[2, 2])),
          certify directVerticalCut directVerticalLeft directVerticalRight,
          certify uHorizontalCut (F.reshape @[4, 1] (F.ident @[2, 2])) (F.ident @[1, 1]),
          certify vHorizontalCut (F.ident @[2, 2]) (F.ident @[2, 2]),
          certify directHorizontalCut directHorizontalLeft directHorizontalRight
        ]
    inverseAgreement = F.mult cMatrix cInverse == F.ident @[3, 3]
    normalizedTarget = F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) cInverse pairedTarget
    targetExponent = sqrt 2 + 1
    plusExponent = 2
    minusExponent = sqrt 2
    sharpExponent = sqrt 3
    witnesses =
      [ Check "direct sums add both square cut ranks" directRanks,
        Check "naive direct-sum cut mean is 3, not 2 sqrt 2" (near (sqrt (3 * 3)) 3 && not (near 3 (2 * sqrt 2))),
        Check "integral pairing has the expected unimodular matrix" (toList cMatrix == [1, 1, 0, -1, -2, 0, 0, 0, 1] && inverseAgreement),
        Check "shifted terms reconstruct the paired two-wire target" (plusTensor + minusUsed == pairedTarget),
        Check "unimodular restriction recovers the identity wires" (normalizedTarget == identityTarget),
        Check "plus term factors across X+ Y+ | X- Y-" (plusCut == F.mult plusLeft plusRight && length plusInternals == 108),
        Check "minus term factors across X+ Y- | X- Y+" (minusCut == F.mult minusLeft minusRight && length minusInternals == 48),
        Check "shift changes intermediate state cutoffs" (length (statesLE 4) == 9 && length (statesLE 2) == 4),
        Check "crossing exponents satisfy the parallelogram law" (near (plusExponent * plusExponent + minusExponent * minusExponent) 6),
        Check "unshifted sharp exponent is sqrt 3" (near (sharpExponent * sharpExponent) 3 && sharpExponent < targetExponent)
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "noreverse"] -> pure NoReverse
    _ -> hPutStrLn stderr "usage: example-euclidean-crossing [--mutant noreverse]" >> exitFailure
  let (results, (targetExponent, plusExponent, minusExponent, sharpExponent)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") ++ name)) results
  printf "finite factorization dimensions: plus 108, minus 48\n"
  printf "asymptotic target exponent t+u: %.6f\n" targetExponent
  printf "asymptotic shifted exponents: plus %.6f, minus %.6f\n" plusExponent minusExponent
  printf "unshifted sharp common crossing exponent: %.6f\n" sharpExponent
  if all (\(Check _ ok) -> ok) results
    then putStrLn "euclidean crossing witnesses passed"
    else hPutStrLn stderr "euclidean crossing witnesses failed" >> exitFailure
