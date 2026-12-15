-- | example-succinct-cook-levin ⟜ NRAM paths and sorted memory-trace checks.
module Main (main) where

import Data.List (find)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | Unsorted
  deriving (Eq, Show)

data Check = Check String Bool

type Bit = Int

data Instruction
  = Guess
  | Store Int
  | Load Int
  | AssertOther
  | Accept
  deriving (Eq, Show)

data Access = Access
  { accessTime :: Int,
    accessAddress :: Int,
    accessBefore :: Bit,
    accessAfter :: Bit
  }
  deriving (Eq, Show)

instance Ord Access where
  compare a b = compare (accessAddress a, accessTime a) (accessAddress b, accessTime b)

data Trace = Trace
  { traceTime :: Int,
    guessRegister :: Bit,
    otherRegister :: Bit,
    traceMemory :: [(Int, Bit)],
    traceAccesses :: [Access],
    traceAccepted :: Bool,
    traceRejected :: Bool
  }
  deriving (Show)

program :: [Instruction]
program = [Guess, Store 7, Store 3, Load 7, AssertOther, Load 3, AssertOther, Accept]

initialTrace :: Trace
initialTrace = Trace 0 0 0 [] [] False False

readMemory :: Int -> [(Int, Bit)] -> Bit
readMemory address memory = maybe 0 snd (find ((== address) . fst) memory)

writeMemory :: Int -> Bit -> [(Int, Bit)] -> [(Int, Bit)]
writeMemory address bit memory = (address, bit) : filter ((/= address) . fst) memory

execute :: [Bit] -> Trace
execute guesses = go guesses 0 initialTrace program
  where
    go _ _ trace [] = trace
    go remaining time trace (instruction : rest)
      | traceAccepted trace || traceRejected trace = trace
      | otherwise = case instruction of
          Guess -> case remaining of
            [] -> trace {traceRejected = True}
            bit : bits -> go bits (time + 1) (trace {traceTime = time + 1, guessRegister = bit}) rest
          Store address ->
            let before = readMemory address (traceMemory trace)
                access = Access time address before (guessRegister trace)
             in go remaining (time + 1) (trace {traceTime = time + 1, traceMemory = writeMemory address (guessRegister trace) (traceMemory trace), traceAccesses = traceAccesses trace <> [access]}) rest
          Load address ->
            let before = readMemory address (traceMemory trace)
                access = Access time address before before
             in go remaining (time + 1) (trace {traceTime = time + 1, otherRegister = before, traceAccesses = traceAccesses trace <> [access]}) rest
          AssertOther -> go remaining (time + 1) (trace {traceTime = time + 1, traceRejected = otherRegister trace /= guessRegister trace}) rest
          Accept -> trace {traceAccepted = guessRegister trace == 1, traceRejected = guessRegister trace /= 1}

data Direction = Ascending | Descending

compareSwap :: Direction -> Int -> Int -> [Access] -> [Access]
compareSwap direction i j records =
  case (find ((== i) . fst) indexed, find ((== j) . fst) indexed) of
    (Just (_, x), Just (_, y)) -> snd <$> fmap replace indexed
      where
        (left, right) = case direction of
          Ascending -> (min x y, max x y)
          Descending -> (max x y, min x y)
        replace (index, value)
          | index == i = (index, left)
          | index == j = (index, right)
          | otherwise = (index, value)
    _ -> records
  where
    indexed = zip [0 ..] records

bitonicSchedule :: [(Direction, Int, Int)]
bitonicSchedule = [(Ascending, 0, 1), (Descending, 2, 3), (Ascending, 0, 2), (Ascending, 1, 3), (Ascending, 0, 1), (Ascending, 2, 3)]

bitonic4 :: [Access] -> [Access]
bitonic4 records = foldl apply records bitonicSchedule
  where
    apply current (direction, i, j) = compareSwap direction i j current

memoryConsistent :: [Access] -> Bool
memoryConsistent = check 0
  where
    check _ [] = True
    check expected (access : rest)
      | accessBefore access /= expected = False
      | otherwise = case rest of
          [] -> True
          next : _
            | accessAddress next == accessAddress access -> check (accessAfter access) rest
            | otherwise -> check 0 rest

directValue :: Int
directValue = length [() | guess <- [0, 1], traceAccepted (execute [guess])]

networkValue :: Mutant -> Int
networkValue mutant = length [() | guess <- [0, 1], validTrace [guess]]
  where
    validTrace guesses =
      let trace = execute guesses
          accesses = traceAccesses trace
          checked = case mutant of
            Exact -> bitonic4 accesses
            Unsorted -> accesses
       in traceAccepted trace && memoryConsistent checked

checks :: Mutant -> ([Check], (Int, Int))
checks mutant = (witnesses, (networkValue mutant, length bitonicSchedule))
  where
    acceptingTrace = execute [1]
    sorted = bitonic4 (traceAccesses acceptingTrace)
    witnesses =
      [ Check "direct NRAM semantics has one accepting path" (directValue == 1),
        Check "trace network agrees with direct NRAM semantics" (networkValue mutant == directValue),
        Check "bitonic sorting orders memory records by address and time" ((accessAddress <$> sorted) == [3, 3, 7, 7] && (accessTime <$> sorted) == [2, 5, 1, 3]),
        Check "four records use six bitonic comparators" (length bitonicSchedule == 6),
        Check "the accepting guess has one valid sorted trace" (traceAccepted acceptingTrace && memoryConsistent sorted && length (traceAccesses acceptingTrace) == 4)
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "unsorted"] -> pure Unsorted
    _ -> hPutStrLn stderr "usage: example-succinct-cook-levin [--mutant unsorted]" >> exitFailure
  let (results, (value, comparators)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "direct accepting paths: %d; trace-network paths: %d\n" directValue value
  printf "memory records: %d; bitonic comparators: %d\n" (length (traceAccesses (execute [1]))) comparators
  if all (\(Check _ ok) -> ok) results
    then putStrLn "succinct Cook-Levin witnesses passed"
    else hPutStrLn stderr "succinct Cook-Levin witnesses failed" >> exitFailure
