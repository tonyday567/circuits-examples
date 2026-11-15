{-# LANGUAGE BlockArguments #-}

-- | Pedagogic meter construction and fuelled convergence.
--
-- 'count' combines the old channel with one new contribution. The result's
-- semigroup therefore selects retention: 'First', 'Last', 'Sum', and lists
-- provide different folds without changing the meter.
module Example.Meter
  ( count,
    converge,
    main,
  )
where

import Circuit.Category (K (..))
import Circuit.Machine (Body (..))
import Circuit.Meter (Meter, nShot)
import Circuit.Tensor (Const (..))
import Data.Int (Int64)
import Data.Monoid (Sum (..))
import Data.Semigroup (First (..), Last (..))
import Data.Text (Text)
import Data.Text qualified as Text
import System.Exit (exitFailure)
import Prelude hiding (init)

-- | Count inputs and combine each result into the caller-selected semigroup.
count :: (Monad m, Semigroup b) => (a -> b) -> Meter m (Sum Int, b) a (Sum Int, b)
count f =
  Body
    (K \a -> pure (1, f a))
    (K \(ch, a) -> pure (ch <> (1, f a)))
    (K (pure . Const))

convergenceFailure :: Int64 -> Either o Text
convergenceFailure n = Right (Text.pack ("function did not converge after " <> show n <> " iterations"))

-- | Stop when the channel satisfies a predicate, or when fuel or inputs run
-- out. Init counts as the first iteration. Success emits once; exhaustion does
-- not emit. This textual failure is example vocabulary, not a core error API.
converge :: (Monad m) => Int64 -> (ch -> Bool) -> Meter m ch a o -> [a] -> m (Either o Text)
converge fuel predicate (Body (K j) (K k) (K e)) inputs
  | fuel <= 0 = pure (convergenceFailure 0)
  | otherwise = case inputs of
      [] -> pure (convergenceFailure 0)
      a : rest -> do
        ch <- j a
        if predicate ch
          then success ch
          else continue 1 ch rest
  where
    success ch = do
      Const o <- e ch
      pure (Left o)
    continue n ch as
      | n >= fuel = pure (convergenceFailure n)
      | otherwise = case as of
          [] -> pure (convergenceFailure n)
          a : rest -> do
            ch' <- k (ch, a)
            let n' = n + 1
            if predicate ch'
              then success ch'
              else continue n' ch' rest

checkEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
checkEqual name expected actual = do
  putStrLn name
  if actual == expected
    then putStrLn "  PASS"
    else do
      putStrLn $ "  FAIL: expected " ++ show expected ++ ", got " ++ show actual
      exitFailure

done :: (Sum Int, b) -> Bool
done (Sum n, _) = n >= 3

main :: IO ()
main = do
  let ascending = [1 ..] :: [Int]
  first <- converge 5 done (count (First . (* 10))) ascending
  latest <- converge 5 done (count (Last . (* 10))) ascending
  checkEqual
    "M1: First and Last select result retention"
    (Left (Sum 3, First 10), Left (Sum 3, Last 30))
    (first, latest)

  summed <- nShot 3 (count (Sum . (+ 1))) (41 :: Int)
  listed <- nShot 3 (count ((: []) . (+ 1))) (41 :: Int)
  checkEqual
    "M2: Sum and lists choose other monoidal folds"
    (Just (Sum 3, Sum 126), Just (Sum 3, [42, 42, 42]))
    (summed, listed)

  exact <- converge 3 done (count (Last . (* 10))) ascending
  immediate <- converge 1 (const True) (count (Last . (* 10))) [7 :: Int]
  checkEqual
    "M3: convergence succeeds at exact fuel and at init"
    (Left (Sum 3, Last 30), Left (Sum 1, Last 70))
    (exact, immediate)

  fuelled <- converge 2 done (count (Last . (* 10))) (repeat (1 :: Int))
  inputs <- converge 5 (const False) (count (Last . (* 10))) ([1, 2] :: [Int])
  empty <- converge 5 done (count (Last . (* 10))) ([] :: [Int])
  zero <- converge 0 done (count (Last . (* 10))) (repeat (1 :: Int))
  negative <- converge (-1) done (count (Last . (* 10))) (repeat (1 :: Int))
  checkEqual
    "M4: fuel and input exhaustion retain their boundaries"
    ( Right (Text.pack "function did not converge after 2 iterations"),
      Right (Text.pack "function did not converge after 2 iterations"),
      Right (Text.pack "function did not converge after 0 iterations"),
      Right (Text.pack "function did not converge after 0 iterations"),
      Right (Text.pack "function did not converge after 0 iterations")
    )
    (fuelled, inputs, empty, zero, negative)

  putStrLn "All meter examples passed."
