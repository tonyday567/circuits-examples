{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}

-- | example-kleene-recursion ⟜ a self-reading controller's exact tensor identity.
module Main (main) where

import NumHask.Array.Fixed qualified as F
import NumHask.Prelude
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

data Mutant = Exact | External
  deriving (Eq, Show)

data Check = Check String Bool

data Branch = IdentityBranch | PlanBranch
  deriving (Eq, Show)

type Tensor = F.Array '[2, 2] Int

data Program = Program
  { programSource :: String,
    exactBranch :: Branch -> Tensor,
    compressedPlan :: Tensor
  }

controllerSource :: String
controllerSource = "kleene-controller-v1"

expectedPlan :: Tensor
expectedPlan = F.array [1, 2, 3, 4]

wrongPlan :: Tensor
wrongPlan = F.array [4, 3, 2, 1]

externalProgram :: Program
externalProgram = Program "external-controller" (const zero) wrongPlan

controller :: Bool -> Program -> Program
controller readSelf self = Program controllerSource branch (planFor (programSource self))
  where
    evaluated = if readSelf then self else externalProgram
    branch IdentityBranch = F.ident
    branch PlanBranch = compressedPlan evaluated
    planFor source = if source == controllerSource then expectedPlan else wrongPlan

selectedSource :: Bool -> Program -> String
selectedSource readSelf self = if readSelf then programSource self else programSource externalProgram

checks :: Mutant -> ([Check], (String, Tensor))
checks mutant = (witnesses, (source, exactZ))
  where
    useSelf = mutant == Exact
    controllerProgram = fix (controller useSelf)
    source = selectedSource useSelf controllerProgram
    exactZ = exactBranch controllerProgram IdentityBranch + exactBranch controllerProgram PlanBranch
    plan = compressedPlan controllerProgram
    witnesses =
      [ Check "the recursion fixed point reads its own controller source" (source == controllerSource),
        Check "the identity branch is the two-wire identity" (exactBranch controllerProgram IdentityBranch == F.ident),
        Check "the plan branch evaluates the fixed controller's compressed plan" (exactBranch controllerProgram PlanBranch == plan && plan == expectedPlan),
        Check "Z of the controller equals identity plus its compressed plan" (exactZ == F.ident + expectedPlan && exactZ == F.array [2, 2, 3, 5])
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "external"] -> pure External
    _ -> hPutStrLn stderr "usage: example-kleene-recursion [--mutant external]" >> exitFailure
  let (results, (source, exactZ)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  putStrLn ("fixed controller source: " <> source)
  putStrLn ("exact Z entries: " <> show (toList exactZ))
  if all (\(Check _ ok) -> ok) results
    then putStrLn "Kleene recursion witnesses passed"
    else hPutStrLn stderr "Kleene recursion witnesses failed" >> exitFailure
