{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | The Body zoo: alternative machine legs, their fusion to 'Step', and
-- conversions between machine, optic, and circuit representations.
--
-- The core lifecycle is input-seeded: 'Body.init' consumes the first input,
-- later 'Body.commit' transitions consume the visible channel and input, and
-- 'Body.emit' observes the committed channel.  The alternatives below make
-- other leg boundaries explicit.  They are examples and law witnesses, not a
-- claim that plain 'Body' carries an input-independent initial state.
--
-- In particular, 'FoldBody' stores @begin :: arr i ch@ and @extract :: arr
-- ch (Maybe o)@.  'fuseFoldBody' supplies the channel copy that an abstract
-- arrow needs, while 'fixedBirth' in circuits-repl handles the narrower pure
-- Repl case without that dictionary.  'LensBody' views the tick-start
-- channel; 'ProfunctorBody' observes after its commit/navigation legs.
-- 'OpticBody' exposes the residual hidden by 'LensBody'.  'Q' makes the two
-- junctions and their connecting map explicit before 'sealQ' hides the
-- residual again.
--
-- >>> let b = FoldBody (const 0) (uncurry (+)) (\c -> Just (c * 2)) :: FoldBody (,) Int (->) Int Int
-- >>> case fuseFoldBody b of Step f -> f (3,4)
-- (7,Just 14)
module Example.BodyZoo
  ( module Circuit.Machine,
    Cell(..),
    Mealy,
    MealyT(..),
    MealyP,
    FoldBody(..),
    TheseBody(..),
    EitherBody(..),
    LensBody(..),
    OpticBody(..),
    ProfunctorBody(..),
    fuseFoldBody,
    fuseTheseBody,
    fuseEitherBody,
    fuseLensBody,
    fuseOpticBody,
    fuseProfunctorBody,
    unfuseEitherBody,
    unfuseTheseBody,
    Q(..),
    YBody,
    ZBody,
    BodyQ,
    SomeQ(..),
    fuseQ,
    sealQ,
    opticToQ,
    bodyBiK,
    bodyAsLens,
    lensAsBody,
    lensBodyAsLens,
    lensAsLensBody,
    lensBodyToOptic,
    opticToLensBody,
    lensAsOptic,
    opticAsLens,
    closedToGenerator,
    mealyToKnot,
    mooreToKnot,
    traceToMoore,
  )
where

import Circuit.Machine
import Circuit.Bimonoid (Copy (..))
import Circuit.Category (BiK (..), Category (..), K (..), (.>))
import Circuit.Poly (Dir, Lens, Poly, Pos, applyLens, lens)
import Circuit.Step (Step (..))
import Circuit.Syntax (evalInto)
import Circuit.Tensor (Cocartesian (..), Const (..), ConstInject (..), SemiTensor (..), Symmetric (..), Tensor, TheseElim (..), Unit, Unital (..), innerSwap, unConst)
import Circuit.Trace (FreeTrace, Knot (..))
import Circuit.Traced (Assoc (..), OuterSwap (..), Strength (..), Trace (..), Unfold (..), (:.) (..))
import Data.Bifunctor (Bifunctor (..))
import Data.These (These (..), these)
import Prelude hiding (id, init, (.))

-- $setup
-- >>> import Example.BodyZoo
-- >>> import Circuit.Poly (applyLens)
-- >>> import Circuit.Tensor (Const (..), unConst)
-- >>> import Circuit.Trace (Knot (..), FreeTrace)
-- >>> import Circuit.Traced (trace)
-- >>> import qualified Circuit.Syntax as S
-- >>> import Data.These (These (..), these)

-- | The fused machine: a given seed leg at the tensor's unit, and one
-- iterating 'Step'. 'Mealy' is the diagonal; 'MealyT' seals the
-- channel existentially.
data Cell t t' ch ch' arr i o = Cell
  { seed :: arr (Unit t) ch,
    step :: Step t t' ch ch' arr i o
  }

type Mealy t ch arr i o = Cell t t ch ch arr i o

data MealyT t arr i o = forall ch. MealyT (Mealy t ch arr i o)

-- | 'MealyT' is a category under the same structural conditions as
-- 'Circuit.Trace.Knot': composition pairs channels and sequences steps.
-- The seed of a composite is the tensor of the two seeds at the unit.
instance forall t arr. (Tensor t arr, Strength t arr) => Category (MealyT t arr) where
  id = MealyT (Cell (unitl' @t) id)
  MealyT (Cell seed2 (Step g)) . MealyT (Cell seed1 (Step f)) =
    MealyT (Cell (unitl' @t .> tensor seed1 seed2) (Step (assoc .> outerSwap .> strength f .> outerSwap .> strength g .> assoc')))

-- | The factored machine: 'init' seeds the channel from the first
-- input, 'commit' writes the channel from the grammared tick, and
-- 'emit' reads the freshly written channel into the target grammar.
-- Because 'emit' reads @ch'@ post-commit, the output carries no direct

-- | The fused counterpart of the core 'MooreP'.
type MealyP t ch arr (p :: Poly) = Mealy t ch arr (Dir p) (Pos p)


-- * the bundles

-- | The strict-fold bundle: a seed at the tensor's unit, a commit leg
-- writing the channel, and a bare extract. 'fuseFoldBody' is the tick;
-- 'begin' is not part of it.
data FoldBody t ch arr i o = FoldBody
  { begin :: arr (Unit t) ch,
    step :: arr (t ch i) ch,
    extract :: arr ch o
  }

-- | The 'These' source-split: one leg per presence pattern. Total, and
-- an isomorphism at the 'These' source — every arrow out of
-- @These ch i@ is uniquely a triple — so 'unfuseTheseBody' inverts
-- 'fuseTheseBody' on the nose.
data TheseBody t' ch ch' arr i o = TheseBody
  { chLeg :: arr ch (t' ch' o),
    iLeg :: arr i (t' ch' o),
    bothLeg :: arr (ch, i) (t' ch' o)
  }

-- | The 'Either' source-split with an explicit collapse. 'collapse' is
-- the identity at @t ~ Either@ — the machine it names; at other tensors
-- it must pick a side and is lossy.
data EitherBody t t' ch ch' arr i o = EitherBody
  { chLeg :: arr ch (t' ch' o),
    iLeg :: arr i (t' ch' o),
    collapse :: arr (t ch i) (Either ch i)
  }

-- | The parallel-legs tick (the lens body): 'set' is the commit corner,
-- 'view' the emit corner reading the tick-start channel — pre-set,
-- where 'Body's emit reads the channel post-commit. The getter/putter
-- split pays a copy of the channel; the 'OpticBody' split pays none in
-- the fuse — a copy is owed only inside a 'focus' whose output and
-- residual share part of the channel.
data LensBody t ch ch' arr i o = LensBody
  { set :: arr (t ch i) ch',
    view :: arr ch o
  }

-- | The residual decomposition of a tick: 'focus' splits the tick-start
-- channel into a residual and the output; 'rebuild' consumes the residual
-- and the tick input into the new channel. The residual is existential —
-- the coend of the optic representation — so bodies that differ by sliding
-- an arrow across the residual are the same tick. Residual-first, so the
-- fuse is one 'innerSwap' at any symmetric tensor: lenses at @(,)@,
-- prisms at 'Either', and a 'These' corner. The fuse owes no copy; any
-- copy is owed inside 'focus', when the residual and the output share
-- part of the channel.
data OpticBody t ch ch' arr i o
  = forall r. OpticBody (arr ch (t r o)) (arr (t r i) ch')

-- | The profunctor-shaped bundle: a pre-compose leg, the nuclear hom
-- 'pmap' — the catalogue's only grammar-free, interface-free leg — and
-- a post-compose leg. The non-uniqueness (outerSwap an automorphism across
-- the pmap|post boundary) is the coend of the profunctor
-- representation theorem; the residual pair @(ch, ch')@ is what a
-- forall would seal.
data ProfunctorBody t ch ch' arr i o = ProfunctorBody
  { pre :: arr (t ch i) ch,
    pmap :: arr ch ch',
    post :: arr ch' o
  }

-- | Fuse a 'FoldBody' into one tick: commit and extract pair at the @(,)@
-- target. Requires 'Copy' on the channel and the cartesian tensor to
-- duplicate the new channel for the extract leg.
--
-- >>> let sb = FoldBody (const 0) (\(c, i) -> c + i) (* 2) :: FoldBody (,) Int (->) Int Int
-- >>> case fuseFoldBody sb of Step f -> f (3, 4 :: Int)
-- (7,14)
fuseFoldBody :: (Tensor (,) arr, Copy arr ch) => FoldBody t ch arr i o -> Step t (,) ch ch arr i o
fuseFoldBody (FoldBody _ k e) = Step (k .> copy .> tensor id e)

-- | Fuse a 'TheseBody' into one tick: the three legs are the 'These'
-- eliminator. Requires 'TheseElim' on the base arrow.
--
-- >>> let tb = TheseBody Left Right (\(c, i) -> Right (c + i)) :: TheseBody Either Int Int (->) Int Int
-- >>> let Step f = fuseTheseBody tb
-- >>> [f (This 5), f (That 5), f (These 3 4)]
-- [Left 5,Right 5,Right 7]
fuseTheseBody :: (TheseElim arr) => TheseBody t' ch ch' arr i o -> Step These t' ch ch' arr i o
fuseTheseBody (TheseBody ch i b) = Step (theseElim ch i b)

-- | Fuse an 'EitherBody' into one tick: 'collapse' to 'Either', then the
-- legs. Requires 'Cocartesian Either' on the base arrow.
--
-- >>> let sb = EitherBody (Left . (* 10)) (Right . (+ 1)) id :: EitherBody Either Either Int Int (->) Int Int
-- >>> let Step f = fuseEitherBody sb
-- >>> [f (Left 5), f (Right 5)]
-- [Left 50,Right 6]
fuseEitherBody :: (Cocartesian Either arr) => EitherBody Either t' ch ch' arr i o -> Step Either t' ch ch' arr i o
fuseEitherBody (EitherBody ch i c) = Step (c .> elim ch i)

-- | Fuse an 'LensBody' into one tick: the parallel legs land at the @(,)@
-- target — 'set' writes the channel while 'view' reads the tick-start
-- channel, pre-set. Routes through the residual decomposition —
-- 'lensBodyToOptic', then 'fuseOpticBody' — so the copy owed is of the
-- channel alone.
--
-- >>> let lb = LensBody (\(c, i) -> c + i) (* 2) :: LensBody (,) Int Int (->) Int Int
-- >>> case fuseLensBody lb of Step f -> f (3, 4 :: Int)
-- (7,6)
fuseLensBody :: (Symmetric (,) arr, OuterSwap (,) arr, Copy arr ch) => LensBody (,) ch ch' arr i o -> Step (,) (,) ch ch' arr i o
fuseLensBody = fuseOpticBody . lensBodyToOptic

-- | Fuse an 'OpticBody' into one tick at any symmetric tensor: focus,
-- swap the output past the input, rebuild.
--
-- >>> let ob = OpticBody (\c -> (c, c * 2)) (\(c, i) -> c + i) :: OpticBody (,) Int Int (->) Int Int
-- >>> case fuseOpticBody ob of Step f -> f (3, 4 :: Int)
-- (7,6)
-- >>> let pr = OpticBody (\c -> if c > 0 then Right (c * 10) else Left c) (either id negate) :: OpticBody Either Int Int (->) Int Int
-- >>> case fuseOpticBody pr of Step f -> [f (Left 3), f (Left (-2)), f (Right 5)]
-- [Right 30,Left (-2),Left (-5)]
fuseOpticBody :: (Symmetric t arr, OuterSwap t arr) => OpticBody t ch ch' arr i o -> Step t t ch ch' arr i o
fuseOpticBody (OpticBody f b) = Step (tensor f id .> innerSwap .> tensor b id)

-- | Fuse a 'ProfunctorBody' into one tick at the 'Const' target: pre, pmap,
-- post, then the 'Const' injection. Requires 'ConstInject' on the base
-- arrow.
--
-- >>> let pb = ProfunctorBody (\(c, i) -> c + i) (* 10) (+ 1) :: ProfunctorBody (,) Int Int (->) Int Int
-- >>> case fuseProfunctorBody pb of Step f -> unConst (f (3, 4 :: Int))
-- 71
fuseProfunctorBody :: (ConstInject arr) => ProfunctorBody t ch ch' arr i o -> Step t Const ch ch' arr i o
fuseProfunctorBody (ProfunctorBody a n o) = Step (a .> n .> o .> constIn)

-- | The 'Either' source-split is universal: every arrow out of
-- @Either ch i@ is uniquely its pair of legs, so a tick at the
-- 'Either' source is exactly an 'EitherBody' with 'collapse' the identity.
-- Inverse to 'fuseEitherBody' — the round trip is witnessed exhaustively in
-- "Axioma.Machine".
--
-- >>> let g = either (Left . (* 2)) (Right . (+ 1)) :: Either Int Int -> Either Int Int
-- >>> let Step h = fuseEitherBody (unfuseEitherBody (Step g))
-- >>> [h (Left 3), h (Right 3)] == [g (Left 3), g (Right 3)]
-- True
unfuseEitherBody :: Step Either t' ch ch' (->) i o -> EitherBody Either t' ch ch' (->) i o
unfuseEitherBody (Step f) = EitherBody (f . Left) (f . Right) id

-- | The 'These' source-split is universal: a tick at the 'These'
-- source is exactly a 'TheseBody'. Inverse to 'fuseTheseBody' — the round trip
-- is witnessed exhaustively in "Axioma.Machine".
--
-- >>> let g = these Left Right (\c i -> Right (c + i)) :: These Int Int -> Either Int Int
-- >>> let Step h = fuseTheseBody (unfuseTheseBody (Step g))
-- >>> [h (This 3), h (That 3), h (These 3 4)] == [g (This 3), g (That 3), g (These 3 4)]
-- True
unfuseTheseBody :: Step These t' ch ch' (->) i o -> TheseBody t' ch ch' (->) i o
unfuseTheseBody (Step f) = TheseBody (f . This) (f . That) (f . uncurry These)

-- * the raw object

-- | The raw two-leg object: one leg emits from a scalar into a tensored
-- junction, one leg absorbs from a tensored junction back into a
-- scalar. The code and its oracles are checked; the reading below is a
-- working taxonomy, not settled design.
--
-- Reading the catalogue through this shape turns on two distinctions.
-- WHICH junction: 'fuseQ' and 'sealQ' act on the middle junction,
-- inside a tick; 'trace' and the runners act on the boundary channel,
-- across ticks, as a fixpoint. REMOVED vs HIDDEN: composition, trace,
-- and the runners compute the channel away — it is no longer carried;
-- existentials hide it — still computed, just untyped ('MooreT',
-- 'MealyT', 'Knot' hide the boundary; 'OpticBody' hides the residual).
-- That gives a grid, @{middle, boundary} × {computed away, hidden}@:
-- 'fuseQ' at middle/computed, 'OpticBody' at middle/hidden, 'trace'
-- and the runners at boundary/computed, 'MooreT'/'MealyT'/'Knot' at
-- boundary/hidden. 'Knot' is the instructive cell: it hides the
-- boundary first, and running it calls 'trace' to remove it. Two
-- further ways a channel can go sit outside the grid: 'Discard' drops
-- it at the end ('foldProcess' extracts the final state, then throws
-- it away; 'Discard' is the general form), and 'MergeNat' collapses two
-- channels into one ('MooreT''s identity spends it). Six ways, across
-- two junctions and two senses of "gone".
--
-- Firmness, honestly graded: 'sealQ' is the coend and is firm;
-- 'trace'/'Knot' are firm; the runners are mostly firm — what a runner
-- does with the channel en route is runner semantics; 'fuseQ' is the
-- squint — it composes the two legs at the middle junction, and the
-- resulting 'Step' still has the boundary at its edges, so a fuse
-- removes a middle junction, not the channel.
--
-- The potential list: 'YBody', 'ZBody', 'BodyQ', and 'OpticBody' are
-- specialisations; 'Poles' trivialises both junctions, which needs the
-- 'Const' grammar; 'LensBody' is a different shape — parallel legs off
-- the tick-start source, not two serial junctions; 'FoldBody',
-- 'TheseBody', and 'EitherBody' are a different shape — three legs;
-- 'ProfunctorBody' is three legs over mixed tensors; 'Cell' is a seed
-- plus an already-fused tick, and 'MooreT' is a sealed machine —
-- neither is a two-leg decomposition.
--
-- Seeds are not part of this shape; the current inventory is
-- 'Cell.seed', 'Body.init', and 'Poles.init' — a typed seed table is
-- the follow-up. Trace and run are not functions on this shape yet:
-- they act on the boundary channel as a fixpoint, and the existing
-- 'Trace' instances live on the traced lane.
data Q t t' a a' b b' arr i o = Q
  { emitLeg :: arr a (t b o),
    absorbLeg :: arr (t' b' i) a'
  }

-- | Y: the channel is the boundary, the map junction internal. The fuse
-- removes the junction, keeping the channel.
type YBody t t' ch ch' m m' arr i o = Q t t' ch ch' m m' arr i o

-- | Z: the map is the boundary, the channel junction internal. The
-- tensors swap with the legs: the emit junction is the @t'@ junction,
-- the absorb junction the @t@ one.
type ZBody t t' ch ch' m m' arr i o = Q t' t m' m ch' ch arr i o

-- | 'Body' as Q: both scalars are the post-commit channel @ch'@ — the
-- emit junction is @ch'@, what 'Body.emit' decorates with the output,
-- and the absorb junction is the tick-start channel @ch@; the seed
-- ('Body.init') sits outside the shape. 'Body''s own fuse composes the
-- legs at the middle junction and keeps the junction at the edges of
-- the target @t' ch' o@ — emit reads the freshly committed channel.
-- That is the composition cell of the grid, not 'fuseQ'-shaped by
-- design; 'Body' IS a specialisation.
type BodyQ t t' ch ch' arr i o = Q t' t ch' ch' ch' ch arr i o

-- | 'Q' with both junction slots sealed to one existential type —
-- 'sealQ' lands here from a named junction, 'opticToQ' from an
-- 'OpticBody'.
data SomeQ t a a' arr i o = forall b. SomeQ (Q t t a a' b b arr i o)

-- | Fuse a 'Q' into one tick at any symmetric tensor: focus the emit
-- junction, swap the output past the input, cross the junction map into
-- the absorb slot. The boundary scalars stay — which junction the map
-- removes decides the discipline. One tensor on both legs; a
-- mixed-tensor fuse needs an interchange law the library does not yet
-- supply.
--
-- >>> let q = Q (\c -> (c, c * 2)) (uncurry (+)) :: Q (,) (,) Int Int Int Int (->) Int Int
-- >>> case fuseQ (* 10) q of Step f -> f (3, 4 :: Int)
-- (34,6)
fuseQ :: (Symmetric t arr, OuterSwap t arr) => arr b b' -> Q t t a a' b b' arr i o -> Step t t a a' arr i o
fuseQ mid (Q e ab) = Step (tensor e id .> innerSwap .> tensor (tensor mid id .> ab) id)

-- | Seal both junction slots to one existential: the coend step from
-- 'Q' to 'OpticBody'.
sealQ :: Q t t a a' b b arr i o -> OpticBody t a a' arr i o
sealQ (Q e ab) = OpticBody e ab

-- | 'OpticBody' as 'Q': the residual is the junction. The junction is
-- sealed existentially in the return; 'sealQ' inverts it.
opticToQ :: OpticBody t a a' arr i o -> SomeQ t a a' arr i o
opticToQ (OpticBody e ab) = SomeQ (Q e ab)

-- | The 'BiK' bridge: a body's commit/emit legs as one BiK arrow. The
-- seed leg is not part of the arrow.
bodyBiK :: Body (,) t' s s (->) i o -> BiK ((,) s) (t' s) i o
bodyBiK (Body _ k p) = BiK (p . k)

-- | The lens bridge: a body's commit/emit legs as a lens — 'init' is
-- out of scope; a lens has no seed station. Diagonal: the view leg
-- reads the tick-start channel, the commit leg writes it, and only at
-- @ch' ~ ch@ do the two share a carrier.
bodyAsLens :: Body (,) Const ch ch (->) i o -> Lens ch ch o i
bodyAsLens (Body _ k e) = lens (unConst . e) (curry k)

-- | A lens plus a seeding is a body: the lens supplies the commit/emit
-- legs, the caller supplies 'init'.
lensAsBody :: (i -> ch) -> Lens ch ch o i -> Body (,) Const ch ch (->) i o
lensAsBody j m = Body j (\(s, i) -> snd (applyLens m s) i) (Const . fst . applyLens m)

-- | The parallel-legs body as a lens. 'view' is the getter (it reads the
-- tick-start channel); 'set' is the putter (it consumes the old channel
-- and the input to produce the new channel). At the diagonal @ch' ~ ch@
-- this is the ordinary lens on the channel; off-diagonal it is a lens
-- whose source position is @ch@ and source direction is @ch'@.
--
-- >>> let lb = LensBody (\(c, i) -> c + i) (* 2) :: LensBody (,) Int Int (->) Int Int
-- >>> let (v, put) = applyLens (lensBodyAsLens lb) 3 in (v, put 4)
-- (6,7)
lensBodyAsLens :: LensBody (,) ch ch' (->) i o -> Lens ch ch' o i
lensBodyAsLens (LensBody s v) = lens v (curry s)

-- | A lens as a parallel-legs body: the lens supplies the pre-set view
-- and the commit leg; the target grammar is @(,)@ because the body
-- exposes both the new channel and the output.
lensAsLensBody :: Lens ch ch' o i -> LensBody (,) ch ch' (->) i o
lensAsLensBody m = LensBody (\(s, i) -> snd (applyLens m s) i) (fst . applyLens m)

-- | Getter/putter into residual form: the residual is the whole channel,
-- and the copy is of the channel alone.
lensBodyToOptic :: (Tensor (,) arr, Copy arr ch) => LensBody (,) ch ch' arr i o -> OpticBody (,) ch ch' arr i o
lensBodyToOptic (LensBody s v) = OpticBody (copy .> tensor id v) s

-- | Residual form back to getter/putter: runs 'focus' on both legs.
-- At @(->)@ only; arr-general would need 'Discard' on @o@ and on the
-- residual.
opticToLensBody :: OpticBody (,) ch ch' (->) i o -> LensBody (,) ch ch' (->) i o
opticToLensBody (OpticBody f b) = LensBody (\(c, i) -> b (fst (f c), i)) (snd . f)

-- | The canonical residual: @r ~ i -> ch'@ — the paper's forward
-- direction, the hom from the tick input to the new channel.
lensAsOptic :: Lens ch ch' o i -> OpticBody (,) ch ch' (->) i o
lensAsOptic m = OpticBody (\c -> let (o, k) = applyLens m c in (k, o)) (\(k, i) -> k i)

-- | Residual form back to a 'Lens': the getter is the output half of
-- 'focus', the putter feeds the residual half and the tick input to
-- 'rebuild'. This runs 'focus' twice — once for the getter, once per
-- put; a store-form constructor in "Circuit.Poly" would call it once.
opticAsLens :: OpticBody (,) ch ch' (->) i o -> Lens ch ch' o i
opticAsLens (OpticBody f b) = lens (snd . f) (\c i -> b (fst (f c), i))

-- | The closed branch as a generator coalgebra: input closed at the
-- tensor's unit, the tick's two legs chained into one arrow on the
-- channel. The body's 'init' is the seed of a run, not of the coalgebra
-- — 'unfold' supplies that — so it is out of scope here.
closedToGenerator :: (Tensor t arr) => Body t t ch ch arr (Unit t) b -> arr ch (t ch b)
closedToGenerator (Body _ k p) = unitr' .> k .> p

-- * Machine / FreeTrace bridges

-- | A sealed Mealy machine is a 'Knot' plus a seed leg. Dropping the seed
-- gives the knot body; the channel type is the machine's hidden channel.
--
-- >>> let win = Cell (const []) (Step (\(ns, i) -> (i : ns, take 3 (i : ns))))
-- >>> S.run (mealyToKnot (MealyT win :: MealyT (,) (->) Int [Int])) 7
-- [7,7,7]
mealyToKnot :: MealyT t arr i o -> Knot t arr i o
mealyToKnot (MealyT (Cell _ (Step f))) = Knot f

-- | A cartesian Moore machine factors into a Mealy-style step by exposing
-- the freshly written channel alongside the output. The initial 'init'
-- leg is not part of the static knot; it belongs to the runner.
--
-- >>> let double = MooreT (Body (const 0) (\(_, i) -> i) (Const . (* 2)))
-- >>> S.run (mooreToKnot double) 5
-- 10
mooreToKnot :: MooreT (,) (->) i o -> Knot (,) (->) i o
mooreToKnot (MooreT (Body _ k o)) = Knot (\(s, i) -> (k (s, i), unConst (o (k (s, i)))))

-- | Fold free traced syntax into 'MooreT (,) (->)': a base arrow becomes
-- a Moore machine whose state is the input, overwritten each tick;
-- composition and trace use the existing 'MooreT' traced-category
-- structure.
--
-- >>> scan (traceToMoore (S.Lift (+ 1) :: FreeTrace (,) (->) Int Int)) [1, 2, 3]
-- [2,3,4]
traceToMoore :: FreeTrace (,) (->) a b -> MooreT (,) (->) a b
traceToMoore = evalInto (\f -> MooreT (Body id snd (\s -> Const (f s))))
