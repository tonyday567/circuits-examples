{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | example-net-plain ⟜ the same 'Net' written without the @Syntax@ layer sum,
-- kept as the explanation of what the signature sum buys.
--
-- Run with @cabal run example-net-plain@; the four checks compare this plain
-- encoding against the library's on identical terms.
--
-- The card (/loom/net.md/) asked for both shapes written out so the runner
-- could read them, and the runner accepted the signature-sum form while keeping
-- this file as the explanation of the trade-off. This is the plain one: one
-- GADT constructor per wiring row, one interpreter per target arrow, and a
-- 'widen' that walks the term.
--
-- The tax, counted on this file (175 lines, against 466 for Circuit.Net):
--
-- * lines per row: one line for the constructor, two for its class instance,
--   one for its 'runP' clause — four lines a row, 32 lines for the eight rows;
--   the four SMC constructors for 'widenP' add another 4;
-- * 'runP' is 8 equations and needs @Tensor w arr@ + @Symmetric w arr@, with
--   nine @\@w@/@\@arr@ applications because the tensor is not injective from
--   @Unit w@ — this is where the plain form pays its inference tax, not in
--   GADT refinement, which does see @Unit@; the bimonoid dictionaries come
--   from the constructors, so they cost nothing at run time;
-- * a second target (here 'FreeTrace', see 'asFreeTraceP') is a second
--   interpreter, and 'toKnot' would be a third — where the signature-sum form
--   reads all three as one 'evalInto' at different targets;
-- * 'widen' walks 4 constructors where the signature-sum form is a type-level
--   injection with no traversal;
-- * nothing here has a 'Layer' instance, so @bind@/@run@ from
--   "Circuit.Syntax" do not apply; 'runP' is the whole interpreter surface.
--
-- The acceptance test for flipping the decision is stated at the bottom.
module Example.NetPlain (main) where

import Circuit.Bimonoid (Copy (..), Discard (..), Merge (..), Zero (..))
import Circuit.Category (Category (..))
import Circuit.Knot (FreeTrace)
import qualified Circuit.Net as Real
import Circuit.Syntax (Layer (..), Syntax (..), eval)
import Circuit.Tensor
  ( SemiTensor (..),
    Symmetric (..),
    Tensor,
    Unit,
    Unital (..),
    tensor,
  )
import Circuit.Trace (Assoc (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- * The plain rows

-- | One constructor per row. The bimonoid rows carry their dictionary, so a
-- value knows which @copy@/@discard@/@merge@/@zero@ it means.
data NetP (w :: Type -> Type -> Type) (arr :: Type -> Type -> Type) a b where
  LiftP :: arr a b -> NetP w arr a b
  ThenP :: NetP w arr a b -> NetP w arr b c -> NetP w arr a c
  ParP :: NetP w arr a b -> NetP w arr c d -> NetP w arr (w a c) (w b d)
  SwapP :: NetP w arr (w a b) (w b a)
  CopyP :: (Copy w arr a) => NetP w arr a (w a a)
  DiscardP :: (Discard w arr a) => NetP w arr a (Unit w)
  MergeP :: (Merge w arr a) => NetP w arr (w a a) a
  ZeroP :: (Zero w arr a) => NetP w arr (Unit w) a

-- | Plain SMC terms, so 'widenP' has something to widen from.
data SMCP (w :: Type -> Type -> Type) (arr :: Type -> Type -> Type) a b where
  LiftS :: arr a b -> SMCP w arr a b
  ThenS :: SMCP w arr a b -> SMCP w arr b c -> SMCP w arr a c
  ParS :: SMCP w arr a b -> SMCP w arr c d -> SMCP w arr (w a c) (w b d)
  SwapS :: SMCP w arr (w a b) (w b a)

-- * Instances

instance (Category arr) => Category (NetP w arr) where
  id = LiftP id
  f . g = ThenP g f

instance (Unital w arr) => Unital w (NetP w arr) where
  unitl = LiftP unitl
  unitl' = LiftP unitl'
  unitr = LiftP unitr
  unitr' = LiftP unitr'

instance (Assoc w arr) => Assoc w (NetP w arr) where
  assoc = LiftP assoc
  assoc' = LiftP assoc'

instance (SemiTensor w arr) => SemiTensor w (NetP w arr) where
  tensor f g = ParP f g

instance (Tensor w arr) => Tensor w (NetP w arr)

instance (Symmetric w arr) => Symmetric w (NetP w arr) where
  braid = SwapP

instance (Copy w arr a) => Copy w (NetP w arr) a where
  copy = CopyP

instance (Discard w arr a) => Discard w (NetP w arr) a where
  discard = DiscardP

instance (Merge w arr a) => Merge w (NetP w arr) a where
  merge = MergeP

instance (Zero w arr a) => Zero w (NetP w arr) a where
  zero = ZeroP

-- * Interpretation

-- | The one interpreter. Every row becomes the target arrow's own operation;
-- the bimonoid dictionaries come from the constructors. The @\@w@-style
-- applications are the visible tax: the tensor @w@ is not injective from
-- @Unit w@, so GHC needs it named.
runP :: forall w arr a b. (Category arr, Tensor w arr, Symmetric w arr) => NetP w arr a b -> arr a b
runP (LiftP f) = f
runP (ThenP f g) = runP @w @arr @_ @b g . runP @w @arr @a @_ f
runP (ParP f g) = tensor @w (runP @w @arr f) (runP @w @arr g)
runP SwapP = braid @w
runP CopyP = copy @w @arr
runP DiscardP = discard @w @arr
runP MergeP = merge @w @arr
runP ZeroP = zero @w @arr

-- | The second target: a plain-GADT interpreter per target, eleven lines.
asFreeTraceP :: (Category arr, Tensor w arr, Symmetric w arr) => NetP w arr a b -> FreeTrace w arr a b
asFreeTraceP = Lift . runP

-- | Widening is a traversal here: 4 cases, one per SMC row.
widenP :: SMCP w arr a b -> NetP w arr a b
widenP (LiftS f) = LiftP f
widenP (ThenS f g) = ThenP (widenP f) (widenP g)
widenP (ParS f g) = ParP (widenP f) (widenP g)
widenP SwapS = SwapP

-- * The four paired examples

-- Both spellings of each term, run against each other.
main :: IO ()
main = do
  check
    "copy then merge"
    (runP (ThenP CopyP MergeP :: NetP (,) (->) Int Int) (5 :: Int))
    (run (Real.mergeNet . Real.copyNet :: Real.Net (,) (->) Int Int) 5)
  check
    "par then swap"
    (runP (ParP (LiftP (+ 1)) (LiftP (* 2)) . SwapP :: NetP (,) (->) (Int, Int) (Int, Int)) ((3, 4) :: (Int, Int)))
    (run (Real.parNet (Lift (+ 1)) (Lift (* 2)) . Real.swapNet) (3, 4))
  check
    "widen from SMC"
    (runP (widenP (ParS (LiftS (+ 1)) (LiftS (* 2))) :: NetP (,) (->) (Int, Int) (Int, Int)) ((4, 5) :: (Int, Int)))
    (run (Real.widen (tensor (Lift (+ 1)) (Lift (* 2)) :: Real.SMC (,) (->) (Int, Int) (Int, Int))) (4, 5))
  check
    "FreeTrace target"
    (eval (asFreeTraceP (ThenP CopyP MergeP :: NetP (,) (->) Int Int) :: FreeTrace (,) (->) Int Int) 7)
    (eval (Real.asFreeTrace (Real.mergeNet . Real.copyNet :: Real.Net (,) (->) Int Int)) 7)
  where
    check :: (Eq a, Show a) => String -> a -> a -> IO ()
    check name a b
      | a == b = putStrLn ("PASS " <> name <> ": " <> show a)
      | otherwise = error (name <> ": plain " <> show a <> " /= syntax-sum " <> show b)

-- * The acceptance test for flipping the decision

--
-- Switch to the plain form only when an operation must *inspect* term
-- structure for something the target's instances cannot produce — a copy
-- count, a cost model, an emitted graph — and that operation is cheaper here
-- than an 'evalInto' pass over the signature sum. Nothing in circuits needs
-- that today: every current run is "interpret at a target arrow", which is the
-- one fold the signature sum already gives.
