-- | example-pipes ⟜ a channel is the lockstep core of a pipe.
--
-- Card ⟜ ~/coffee/loom/pipes-example.md
--
-- @pipes@ is the nearest neighbour with a name for both of a channel's legs:
-- 'P.await' consumes an input, 'P.yield' produces an output, and a @Pipe@ is a
-- coroutine that may use either at will. A 'Body' is the fragment of that
-- world which does exactly one of each per cycle, with the channel carried
-- between them. Read forwards, the channel parameter becomes @State s@ and
-- both legs become state actions; read backwards, only a pipe whose cycles
-- are exactly @await@ then @yield@ comes back as a channel, and the pipe
-- constructors say so — which is the whole reason the reverse is 'Maybe'.
--
-- Forward, a 'Body' at the function and pair corner:
--
-- * 'toPipeState' — @Pipe i o (State s) ()@: the channel is the state, no seed
--   argument, @evalState@ supplies the initial channel.
-- * 'toPipe' — the same cycle with the channel on the stack, in @Identity@.
-- * 'toProducer' — the emit leg as a 'Producer'.
-- * 'toConsumer' — the commit leg as a 'Consumer'.
--
-- Reverse:
--
-- * 'fromPipeStep' — one cycle of a pipe, read back: await, run, respond, and
--   hand back the output beside the pipe that remains. @Nothing@ when the
--   pipe ends, responds before awaiting, or awaits twice before responding.
-- * 'readEmit' — the emit half read back from a 'Producer' with 'P.next'.
--
-- Run with @cabal run example-pipes@; it exits non-zero if any check fails.
module Example.Pipes (main) where

import Circuit.Channel (Body, Channel (..))
import Control.Monad (forever)
import Control.Monad.State.Strict (State, evalState, execState, get, put, runState)
import Data.Functor.Identity (Identity)
import Pipes (Consumer, Pipe, Producer, next, (>->))
import Pipes qualified as P
import Pipes.Internal (Proxy (..))
import Pipes.Prelude qualified as PP
import System.Exit (exitFailure, exitSuccess)

-- ---------------------------------------------------------------------------
-- forward: channel to pipe
-- ---------------------------------------------------------------------------

-- | The body as a pipe in @State s@. The channel parameter is the monad, so
-- there is no seed argument; 'evalState' supplies the initial channel.
toPipeState :: (Body (,) (,) s s (->) i o) -> Pipe i o (State s) ()
toPipeState (Channel c e) = forever $ do
  i <- P.await
  s <- P.lift get
  let s' = c (s, i)
      (s'', o) = e s'
  P.lift (put s'')
  P.yield o

-- | The same cycle with the channel on the stack. Kept as the agreement check
-- on 'toPipeState': both readings produce the same observations.
toPipe :: (Body (,) (,) s s (->) i o) -> s -> Pipe i o Identity ()
toPipe (Channel c e) s0 = go s0
  where
    go s = do
      i <- P.await
      let s' = c (s, i)
          (s'', o) = e s'
      P.yield o
      go s''

-- | The emit leg alone: a 'Producer' in @State s@. The input is never awaited,
-- so only a body whose observation does not depend on the input reads this
-- way; the channel still moves when 'emit' returns a fresh channel.
toProducer :: (Body (,) (,) s s (->) i o) -> Producer o (State s) ()
toProducer (Channel _ e) = forever $ do
  s <- P.lift get
  let (s', o) = e s
  P.lift (put s')
  P.yield o

-- | The commit leg alone: a 'Consumer' in @State s@. The input is awaited and
-- folded into the channel; the output slot is dropped, since a consumer's
-- contract in pipes is to consume rather than to emit.
toConsumer :: (Body (,) (,) s s (->) i o) -> Consumer i (State s) ()
toConsumer (Channel c _) = forever $ do
  i <- P.await
  s <- P.lift get
  P.lift (put (c (s, i)))

-- ---------------------------------------------------------------------------
-- reverse: pipe to channel
-- ---------------------------------------------------------------------------

-- | One cycle of a pipe, read back. Walk to the first request, feed it the
-- input, run the pipe's state actions, and stop at the first response: the
-- output and the pipe that remains.
--
-- 'Nothing' is the channel boundary: a pipe that ends, that responds without
-- awaiting, or that awaits twice before responding is more than a channel can
-- say, and no channel reads it back.
fromPipeStep :: (Pipe i o (State s) ()) -> i -> State s (Maybe (o, Pipe i o (State s) ()))
fromPipeStep p i = go p
  where
    go (M m) = m >>= go
    go (Request _ k) = respond (k i)
    go (Respond o k) = pure (Just (o, k ()))
    go (Pure _) = pure Nothing
    respond (M m) = m >>= respond
    respond (Respond o k) = pure (Just (o, k ()))
    respond (Request _ _) = pure Nothing
    respond (Pure _) = pure Nothing

-- | The emit half read back from a producer: one 'next' step, with the state
-- action it performs. @Nothing@ when the producer ends before responding.
readEmit :: (Producer o (State s) ()) -> s -> Maybe (s, o)
readEmit prod s = case runState (next prod) s of
  (Left (), _) -> Nothing
  (Right (o, _), s') -> Just (s', o)

-- ---------------------------------------------------------------------------
-- fixtures: the tutorial's running sum, and a counter whose channel moves
-- ---------------------------------------------------------------------------

-- | The pipes tutorial's running sum as a channel body:
-- @commit (n, i) = n + i@, @emit n = (n, n)@ — commit adds, emit observes.
sumBody :: Body (,) (,) Int Int (->) Int Int
sumBody = Channel (\(n, i) -> n + i) (\n -> (n, n))

-- | A body whose channel advances on every emit: commit adds the input, emit
-- returns the next channel beside the observation, so a producer of it counts.
counterBody :: Body (,) (,) Int Int (->) Int Int
counterBody = Channel (\(n, i) -> n + i) (\n -> (n + 1, n))

-- | A pipe that awaits twice per yield: not a channel. This is the witness
-- for why the reverse is partial.
doubleAwait :: Pipe Int Int (State Int) ()
doubleAwait = forever $ do
  a <- P.await
  b <- P.await
  P.yield (a + b)

-- ---------------------------------------------------------------------------
-- main: the forward outputs, the reverse round trip, and the boundary
-- ---------------------------------------------------------------------------

main :: IO ()
main = do
  let tutorial = evalState (PP.toListM (P.each [1 .. 10 :: Int] >-> toPipeState sumBody)) 0
      stacked = PP.toList (P.each [1 .. 10 :: Int] >-> toPipe sumBody 0)
      produced = evalState (PP.toListM (toProducer counterBody >-> PP.take 5)) 0
      consumed = execState (P.runEffect (P.each [1 .. 10 :: Int] >-> toConsumer sumBody)) 0
      -- the channel's own step, for comparison with the pipe read back
      channelStep s i =
        let s' = commit sumBody (s, i)
            (s'', o) = emit sumBody s'
         in (s'', o)
      pipeBack i s = case runState (fromPipeStep (toPipeState sumBody) i) s of
        (Nothing, _) -> Nothing
        (Just (o, _), s') -> Just (s', o)
      roundTrip = all (\(s, i) -> pipeBack i s == Just (channelStep s i)) [(0, 1), (1, 2), (5, 3), (10, -4)]
      emitted = readEmit (toProducer counterBody) 0
      twice = fst (runState (fromPipeStep doubleAwait 1) 0)
  results <-
    sequence
      [ check "toPipeState  each [1..10]" (show tutorial) "[1,3,6,10,15,21,28,36,45,55]",
        check "toPipe       each [1..10]" (show stacked) "[1,3,6,10,15,21,28,36,45,55]",
        check "toProducer   take 5" (show produced) "[0,1,2,3,4]",
        check "toConsumer   execState" (show consumed) "55",
        check "fromPipeStep agrees with commit/emit" (show roundTrip) "True",
        check "readEmit    first observation" (show emitted) "Just (1,0)",
        check "doubleAwait is not channel-shaped" (show (fmap fst twice)) "Nothing"
      ]
  if and results
    then putStrLn "🟢 pipes: a channel is the lockstep core of a pipe" >> exitSuccess
    else putStrLn "🔴 pipes: a check contradicted its expectation" >> exitFailure

check :: (Eq a, Show a) => String -> a -> a -> IO Bool
check label got want =
  let ok = got == want
   in putStrLn ((if ok then "PASS " else "FAIL ") <> label <> " · got " <> show got <> (if ok then "" else " · want " <> show want))
        >> pure ok
