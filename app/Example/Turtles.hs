-- | example-turtles ⟜ What is a channel? Turtles all the way down — and then
-- the elimination that makes it ordinary Haskell again.
--
-- circuits adds something to the base arrow: a channel (a carried state and a
-- fresh one), a tensor (wiring), a trace (feedback). Every one of those can be
-- added again on top of the result, which is the turtle: a channel whose state is
-- a channel, a container read as a machine, a runner that is itself a value.
--
-- The point of the example is the other direction. circuits also *eliminates*
-- what it adds, and the elimination is ordinary function application: 'fuse'
-- composes the two legs into a step, 'seal' pins the carried channel to the unit,
-- and the resulting arrow is applied with @$@. When the container is a
-- 'Traversable', the elimination is @mapAccumL@ — the standard Haskell function —
-- and when it is only a coalgebra, the loop is hand recursion over 'uncons' with
-- the same order and the same answers.
--
-- Four levels, each one closed by an ordinary function:
--
-- 1. the arrow:      @sq :: Int -> Int@
-- 2. the channel:    a shift register, state = last input
-- 3. the container:  'tape' (mapAccumL) and the uncons loop, agreeing
-- 4. the closure:    'seal' turns the step into a function of the inputs alone
--
-- Run with @cabal run example-turtles@.
module Example.Turtles (main) where

import Circuit.Channel (Step (..), Step, seal, tape)
import Circuit.Uncons (These (..), uncons)
import Data.List (mapAccumL)

-- * Level 1 — the arrow, and nothing else

sq :: Int -> Int
sq x = x * x

-- | Level 2 — a channel: the shift register @(s, i) -> (i, s)@, observing the
-- state it is about to overwrite. This is the smallest thing circuits adds that
-- a plain function cannot express in one value.
shift :: Step (,) (,) Int Int (->) Int Int
shift = Step (\(s, i) -> (i, s))

-- | Level 3a — run the step over a traversable container. @tape@ is
-- @mapAccumL@: the channel is the accumulator, the container decides the order.
tapeMapAccumL :: [Int] -> Int -> (Int, [Int])
tapeMapAccumL xs ch0 = case tape shift of Step g -> g (ch0, xs)

-- | Level 3b — the same loop written from the container's coalgebra alone. No
-- 'Traversable' constraint, no @mapAccumL@: hand recursion over 'uncons'.
tapeUncons :: [Int] -> Int -> (Int, [Int])
tapeUncons = go
  where
    go [] s = (s, [])
    go xs s = case uncons xs of
      This a -> let (s', o) = step (s, a) in (s', [o])
      That _ -> (s, [])
      These a rest ->
        let (s1, o1) = step (s, a)
            (s2, os) = go rest s1
         in (s2, o1 : os)
    step (s, i) = (i, s)

-- | Level 3c — the standard Haskell spelling, with no circuits vocabulary at
-- all. This is the elimination the example is about.
normalHaskell :: [Int] -> Int -> (Int, [Int])
normalHaskell xs ch0 = mapAccumL (\s i -> (i, s)) ch0 xs

-- | Level 4 — close the channel: @seal@ pins the carried channel to the unit, so
-- the step becomes a function of the inputs alone. @fst@-ing it away is the last
-- elimination, and then the arrow is applied with ordinary function application.
sealed :: [Int] -> [Int]
sealed xs = case seal (tape shift) of Step g -> snd (g (0, xs))

samples :: [[Int]]
samples = [[], [1], [1, 2, 3], [5, -2, 7, 1]]

main :: IO ()
main = do
  putStrLn "turtles ⟜ arrow -> channel -> container -> closure"
  putStrLn $ "  level 1 (arrow):   sq 7 = " <> show (sq 7)
  mapM_ one samples
  putStrLn ""
  putStrLn "each level is eliminated by an ordinary function:"
  putStrLn "  fuse  :: Channel -> Step        (two legs become one arrow)"
  putStrLn "  tape  :: Step -> [i] -> (ch, [o]) (mapAccumL; traverse in State)"
  putStrLn "  uncons:: [i] -> These i [i]     (the container as a coalgebra)"
  putStrLn "  seal  :: Step -> ((ch,i) -> ((),o))  (the channel becomes ())"
  putStrLn "when Traversable is in scope, use mapAccumL and skip the loop."
  where
    one xs = do
      let a = tapeMapAccumL xs 0
          b = tapeUncons xs 0
          c = normalHaskell xs 0
          d = sealed xs
      putStrLn $
        "  level 3/4 " <> show xs
          <> " tape=" <> show a
          <> " uncons=" <> show b
          <> " mapAccumL=" <> show c
          <> " sealed=" <> show d
          <> (if a == b && a == c && snd a == d then "  AGREE" else "  DISAGREE")
