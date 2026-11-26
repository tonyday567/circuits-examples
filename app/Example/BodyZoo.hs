{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Explicit two-junction plumbing and cross-lane machine bridges.
--
-- The body factorisations and lens conversions live in "Circuit.Channel";
-- Moore and Mealy machines live in "Circuit.Channel". This module keeps 'Q'
-- as the named-junction companion to 'OpticBody', together with 'fuseQ',
-- 'sealQ', and the Moore/Mealy bridges to free traced syntax.
module Example.BodyZoo
  ( Q (..),
    YBody,
    ZBody,
    BodyQ,
    SomeQ (..),
    fuseQ,
    sealQ,
    opticToQ,
    mealyToKnot,
    mooreToKnot,
    traceToMoore,
  )
where

import Circuit.Channel (Channel (..), Moore, OpticBody (..), Step (..))
import Circuit.Category (Category (..), (.>))
import Circuit.Syntax qualified as S
import Circuit.Tensor (SemiTensor (..), Symmetric (..), innerSwap)
import Circuit.Trace (FreeTrace, Knot (..))
import Circuit.Traced (OuterSwap (..))
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Channel (scanM)
-- >>> import qualified Circuit.Syntax as S

-- | The raw two-leg object: one leg emits from a scalar into a tensored
-- junction, one leg absorbs from a tensored junction back into a scalar.
--
-- 'fuseQ' composes through the middle junction; 'sealQ' hides it as an
-- 'OpticBody' residual. Boundary channels remain visible in the resulting
-- 'Step'. Braiding and sliding rearrange the plumbing without committing to
-- the Body commit/emit route or the LensBody parallel route.
data Q t t' a a' b b' arr i o = Q
  { emitLeg :: arr a (t b o),
    absorbLeg :: arr (t' b' i) a'
  }

-- | Y: the channel is the boundary, the map junction internal.
type YBody t t' ch ch' m m' arr i o = Q t t' ch ch' m m' arr i o

-- | Z: the map is the boundary, the channel junction internal.
type ZBody t t' ch ch' m m' arr i o = Q t' t m' m ch' ch arr i o

-- | 'Body' as Q: both scalars are the post-commit channel @ch'@. Any initial
-- channel arrow sits outside the shape.
type BodyQ t t' ch ch' arr i o = Q t' t ch' ch' ch' ch arr i o

-- | 'Q' with both junction slots sealed to one existential type.
data SomeQ t a a' arr i o = forall b. SomeQ (Q t t a a' b b arr i o)

-- | Fuse a 'Q' at any symmetric tensor: focus the emit junction, swap the
-- output past the input, and cross the junction map into the absorb slot.
--
-- >>> let q = Q (\c -> (c, c * 2)) (uncurry (+)) :: Q (,) (,) Int Int Int Int (->) Int Int
-- >>> case fuseQ (* 10) q of Step f -> f (3, 4 :: Int)
-- (34,6)
fuseQ :: (Symmetric t arr, OuterSwap t arr) => arr b b' -> Q t t a a' b b' arr i o -> Step t t a a' arr i o
fuseQ mid (Q e ab) = Step (tensor e id .> innerSwap .> tensor (tensor mid id .> ab) id)

-- | Seal both junction slots to one existential: the coend step from 'Q' to
-- 'OpticBody'.
sealQ :: Q t t a a' b b arr i o -> OpticBody t a a' arr i o
sealQ (Q e ab) = OpticBody e ab

-- | 'OpticBody' as 'Q': the residual is the junction.
opticToQ :: OpticBody t a a' arr i o -> SomeQ t a a' arr i o
opticToQ (OpticBody e ab) = SomeQ (Q e ab)

-- | A fused Mealy step is already a 'Knot' body; the runner's seed is not part
-- of that conversion.
--
-- >>> let win = Step (\(ns, i) -> (i : ns, take 3 (i : ns)))
-- >>> S.run (mealyToKnot win) 7
-- [7,7,7]
mealyToKnot :: Step t t ch ch arr i o -> Knot t arr i o
mealyToKnot (Step f) = Knot f

-- | A cartesian Moore machine factors into a Mealy-style step by exposing
-- the freshly written channel alongside the output. The initial channel
-- belongs to the runner.
--
-- >>> let double = Channel (\(_, i) -> i) (\i -> ((), i * 2)) :: Moore (,) Int (->) Int Int
-- >>> S.run (mooreToKnot double) 5
-- 10
mooreToKnot :: Moore (,) ch (->) i o -> Knot (,) (->) i o
mooreToKnot (Channel c e) = Knot (\(s, i) -> let s' = c (s, i) in (s', snd (e s')))

-- | Fold free traced syntax into a visible-channel 'Moore': a base arrow
-- becomes a machine whose channel is the latest input.
--
-- >>> scanM 0 (traceToMoore (S.Lift (+ 1) :: FreeTrace (,) (->) Int Int)) [1, 2, 3]
-- [0,2,3,4]
traceToMoore :: forall a b. FreeTrace (,) (->) a b -> Moore (,) a (->) a b
traceToMoore t = Channel (\(_, i) -> i) (\i -> ((), S.run (S.evalInto Arr t :: Knot (,) (->) a b) i))
