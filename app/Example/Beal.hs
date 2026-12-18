{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | example-beal ⟜ the finite power search in Beal's conjecture, Lemma 2.1.
--
-- The default run checks an independently calculated 2^20 tally. @--full@
-- reproduces the published search below 2^57. @--mutant gcd@ treats every
-- hit as coprime and must fail.
module Main (main) where

import Data.Bits (shiftL)
import Data.Proxy (Proxy (..))
import Data.Set qualified as Set
import Data.Vector.Unboxed qualified as VU
import Data.Word (Word64)
import GHC.TypeNats (KnownNat, SomeNat (..), someNatVal)
import NumHask.Array.Fixed.Unboxed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)
import Prelude qualified as P

data Mutant = Exact | NoGcd
  deriving (Eq, Show)

data Check = Check String Bool

data Powers = forall n. (KnownNat n) => Powers (F.Array '[n] Word64)

data Counts = Counts
  { pairs :: !Word64,
    sumHits :: !Word64,
    primitiveSumHits :: !Word64,
    differenceHits :: !Word64,
    primitiveDifferenceHits :: !Word64
  }
  deriving (Eq, Show)

data Result = Result
  { powerCount :: !Int,
    targetCount :: !Int,
    counts :: !Counts
  }
  deriving (Eq, Show)

instance Semigroup Counts where
  Counts p s ps d pd <> Counts p' s' ps' d' pd' = Counts (p + p') (s + s') (ps + ps') (d + d') (pd + pd')

instance Monoid Counts where
  mempty = Counts 0 0 0 0 0

pack :: [Word64] -> Powers
pack xs = case someNatVal (fromIntegral (length xs)) of
  SomeNat (_ :: Proxy n) -> Powers (F.array @'[n] xs)

higherPowers :: Word64 -> [Word64]
higherPowers n = Set.toAscList (Set.fromList (one : concatMap fromBase bases))
  where
    bases = takeWhile (\b -> b * b * b * b < n) [2 ..]
    fromBase b = extend (b * b * b * b)
      where
        extend p = p : bool [] (extend (p * b)) (p <= (n - one) `div` b)

cubes :: Word64 -> [Word64]
cubes n = takeWhile (< n) [b * b * b | b <- [one ..]]

member :: (KnownNat n) => F.Array '[n] Word64 -> Word64 -> Bool
member a x = locate zero (VU.length v)
  where
    v = F.asVector a
    locate !lo !hi
      | lo >= hi = False
      | otherwise = case compare (VU.unsafeIndex v mid) x of
          LT -> locate (mid + one) hi
          EQ -> True
          GT -> locate lo mid
      where
        mid = lo + (hi - lo) `div` 2
{-# INLINE member #-}

primitive :: Mutant -> Word64 -> Word64 -> Bool
primitive Exact u v = P.gcd u v == one
primitive NoGcd _ _ = True

visit :: (KnownNat m) => Mutant -> F.Array '[m] Word64 -> Word64 -> Word64 -> Counts
visit mutant t u v = mempty {pairs = one} <> sumCount <> differenceCount
  where
    coprime = primitive mutant u v
    sumCount = bool mempty (mempty {sumHits = one, primitiveSumHits = bool zero one coprime}) (member t (u + v))
    differenceCount = bool mempty (mempty {differenceHits = one, primitiveDifferenceHits = bool zero one coprime}) (member t (v - u))
{-# INLINE visit #-}

tally :: (KnownNat n, KnownNat m) => Mutant -> F.Array '[n] Word64 -> F.Array '[m] Word64 -> Counts
tally mutant s t = outer zero mempty
  where
    sv = F.asVector s
    n = VU.length sv
    outer !i !acc
      | i >= n = acc
      | otherwise = outer (i + one) (inner i (VU.unsafeIndex sv i) i acc)
    inner !i !u !j !acc
      | j >= n = acc
      | otherwise = inner i u (j + one) (acc <> visit mutant t u (VU.unsafeIndex sv j))

search :: Mutant -> Int -> Result
search mutant bits = case pack higher of
  Powers s -> case pack target of
    Powers t -> Result (F.size s) (F.size t) (tally mutant s t)
  where
    n = one `shiftL` bits
    higher = higherPowers n
    target = Set.toAscList (Set.fromList higher `Set.union` Set.fromList (cubes n))

smallExpected :: Result
smallExpected = Result 65 153 (Counts 2145 17 0 19 0)

fullExpected :: Result
fullExpected = Result 23299 546773 (Counts 271433350 167 0 258 0)

checks :: Mutant -> Int -> ([Check], Result)
checks mutant bits = (witnesses, result)
  where
    result = search mutant bits
    expected = bool smallExpected fullExpected (bits == 57)
    witnesses =
      [ Check (bool "small independent tally is exact" "Lemma 2.1 tally is exact" (bits == 57)) (result == expected),
        Check "no hit is coprime" (primitiveSumHits (counts result) == zero && primitiveDifferenceHits (counts result) == zero)
      ]

main :: IO ()
main = do
  args <- getArgs
  (bits, mutant) <- case args of
    [] -> pure (20, Exact)
    ["--full"] -> pure (57, Exact)
    ["--mutant", "gcd"] -> pure (20, NoGcd)
    ["--full", "--mutant", "gcd"] -> pure (57, NoGcd)
    ["--mutant", "gcd", "--full"] -> pure (57, NoGcd)
    _ -> hPutStrLn stderr "usage: example-beal [--full] [--mutant gcd]" >> exitFailure
  let (results, Result s t (Counts p sums primitiveSums differences primitiveDifferences)) = checks mutant bits
      n = one `shiftL` bits :: Word64
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "N=%d |S|=%d |T|=%d pairs=%d\n" n s t p
  printf "u+v hits=%d coprime=%d\n" sums primitiveSums
  printf "v-u hits=%d coprime=%d\n" differences primitiveDifferences
  if all (\(Check _ ok) -> ok) results
    then putStrLn "Beal finite-search witnesses passed"
    else hPutStrLn stderr "Beal finite-search witnesses failed" >> exitFailure
