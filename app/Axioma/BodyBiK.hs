-- | The Body-to-@BiK@ bridge, witnessed at the zoo.
--
-- 'bodyBiK' reads a 'Body' as one @BiK@ arrow: commit and emit fuse into a
-- single arrow, and the @BiK@ distribution supplies the branching a body's
-- emit does not have. The row below is the machine reading of that bridge —
-- stage one's emit returns @Left@, so the composite short-circuits and stage
-- two never runs.
--
-- The @BiK@ algebra itself — identity, associativity, spend — is core
-- evidence and stays in the @circuits@ axioma suite.
module Axioma.BodyBiK
  ( bodyBiKTopic,
  )
where

import Axioma.Common (Verbosity (..), checkV)
import Circuit.Category (BiK (..), id, (.))
import Circuit.Machine (Body (..))
import Control.Monad (when)
import Example.BodyZoo (bodyBiK)
import Prelude hiding (id, (.))

-- | The @Either@ row: the first stage's emit returns @Left@, so the composite
-- stops there. 'Body.init' is unused by the bridge — 'bodyBiK' reads only the
-- commit and emit legs.
jermaineEitherOk :: Bool
jermaineEitherOk =
  runBiK (stageTwo . stageOne) (5, 0) == Left 6
  where
    stageOne =
      bodyBiK
        ( Body
            id
            (\(s, _) -> s + 1)
            (\s -> Left s) ::
            Body (,) Either Int Int (->) Int Int
        )
    stageTwo = bodyBiK (Body id (\(s, _) -> s * 2) (\s -> Right (s + 100)))

bodyBiKTopic :: Verbosity -> IO [Bool]
bodyBiKTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Body-BiK bridge oracles"
  sequence
    [ checkV verbosity "jermaine row at Either: stage one's Left short-circuits the composite; a fall-through reaches stage two and fails this clause" jermaineEitherOk
    ]
