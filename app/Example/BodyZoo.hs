{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE ExistentialQuantification #-}

-- | Explicit two-junction plumbing and cross-lane machine bridges.
--
-- The body factorisations and lens conversions live in "Circuit.Body";
-- Moore and Mealy machines live in "Circuit.Machine". This module keeps 'Q'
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

import Circuit.Body (OpticBody (..))
import Circuit.Category (Category (..), (.>))
import Circuit.Machine (MealyT (..), Moore (..), MooreT (..))
import Circuit.Step (Cell (..), Step (..))
import Circuit.Syntax (evalInto)
import Circuit.Tensor (SemiTensor (..), Symmetric (..), innerSwap)
import Circuit.Trace (FreeTrace, Knot (..))
import Circuit.Traced (OuterSwap (..))
import Prelude hiding (id, (.))

-- $setup
-- >>> import Circuit.Machine (scan)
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

-- | 'Body' as Q: both scalars are the post-commit channel @ch'@. The seed
-- ('Body.init') sits outside the shape.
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

-- | A sealed Mealy machine is a 'Knot' plus a seed leg. Dropping the seed
-- gives the knot body; the channel type is the machine's hidden channel.
--
-- >>> let win = Cell (const []) (Step (\(ns, i) -> (i : ns, take 3 (i : ns))))
-- >>> S.run (mealyToKnot (MealyT win :: MealyT (,) (->) Int [Int])) 7
-- [7,7,7]
mealyToKnot :: MealyT t arr i o -> Knot t arr i o
mealyToKnot (MealyT (Cell _ (Step f))) = Knot f

-- | A cartesian Moore machine factors into a Mealy-style step by exposing
-- the freshly written channel alongside the output. The initial 'init' leg
-- belongs to the runner.
--
-- >>> let double = MooreT (Moore (const 0) (\(_, i) -> i) (* 2))
-- >>> S.run (mooreToKnot double) 5
-- 10
mooreToKnot :: MooreT (,) (->) i o -> Knot (,) (->) i o
mooreToKnot (MooreT (Moore _ c e)) = Knot (\(s, i) -> (c (s, i), e (c (s, i))))

-- | Fold free traced syntax into 'MooreT (,) (->)': a base arrow becomes a
-- Moore machine whose state is the input, overwritten each tick.
--
-- >>> scan (traceToMoore (S.Lift (+ 1) :: FreeTrace (,) (->) Int Int)) [1, 2, 3]
-- [2,3,4]
traceToMoore :: FreeTrace (,) (->) a b -> MooreT (,) (->) a b
traceToMoore = evalInto (\f -> MooreT (Moore id snd f))
