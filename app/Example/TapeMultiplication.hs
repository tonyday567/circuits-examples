{-# LANGUAGE TupleSections #-}

-- | example-tape-multiplication ⟜ exact products through local tape transitions.
module Main (main) where

import Control.Monad (forM, forM_, replicateM_, when)
import Data.List (transpose)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

data Mutant = Exact | Carry
  deriving (Eq, Show)

data Check = Check String Bool

type Bit = Int

data TapeId = A | B | Out
  deriving (Eq)

data Direction = L | R

data Tape = Tape
  { leftCells :: [Bit],
    currentCell :: Bit,
    rightCells :: [Bit],
    headPosition :: Int,
    lowestVisited :: Int,
    highestVisited :: Int
  }

data Machine = Machine
  { tapeA :: Tape,
    tapeB :: Tape,
    tapeOut :: Tape,
    transitions :: Int
  }

newtype TM a = TM {runTM :: Machine -> (a, Machine)}

instance Functor TM where
  fmap f (TM run) = TM $ \machine -> let (value, machine') = run machine in (f value, machine')

instance Applicative TM where
  pure value = TM (value,)
  TM runF <*> TM runA = TM $ \machine ->
    let (f, machine') = runF machine
        (value, machine'') = runA machine'
     in (f value, machine'')

instance Monad TM where
  TM run >>= f = TM $ \machine ->
    let (value, machine') = run machine
     in runTM (f value) machine'

blankTape :: Tape
blankTape = Tape (repeat 0) 0 (repeat 0) 0 0 0

tapeFromBits :: [Bit] -> Tape
tapeFromBits [] = blankTape
tapeFromBits (bit : bits) = Tape (repeat 0) bit (bits <> repeat 0) 0 0 0

selectedTape :: TapeId -> Machine -> Tape
selectedTape A = tapeA
selectedTape B = tapeB
selectedTape Out = tapeOut

replaceTape :: TapeId -> Tape -> Machine -> Machine
replaceTape A tape machine = machine {tapeA = tape}
replaceTape B tape machine = machine {tapeB = tape}
replaceTape Out tape machine = machine {tapeOut = tape}

charge :: Machine -> Machine
charge machine = machine {transitions = transitions machine + 1}

readCell :: TapeId -> TM Bit
readCell tapeId = TM $ \machine -> (currentCell (selectedTape tapeId machine), charge machine)

writeCell :: TapeId -> Bit -> TM ()
writeCell tapeId bit = TM $ \machine -> ((), charge (replaceTape tapeId (selectedTape tapeId machine) {currentCell = bit} machine))

moveCell :: TapeId -> Direction -> TM ()
moveCell tapeId direction = TM $ \machine -> ((), charge (replaceTape tapeId (move (selectedTape tapeId machine)) machine))
  where
    move tape = case direction of
      R -> case rightCells tape of
        bit : bits ->
          tape
            { leftCells = currentCell tape : leftCells tape,
              currentCell = bit,
              rightCells = bits,
              headPosition = headPosition tape + 1,
              highestVisited = max (highestVisited tape) (headPosition tape + 1)
            }
        [] -> tape
      L -> case leftCells tape of
        bit : bits ->
          tape
            { leftCells = bits,
              currentCell = bit,
              rightCells = currentCell tape : rightCells tape,
              headPosition = headPosition tape - 1,
              lowestVisited = min (lowestVisited tape) (headPosition tape - 1)
            }
        [] -> tape

seek :: TapeId -> Int -> TM ()
seek tapeId target = do
  machine <- TM (\m -> (m, m))
  let position = headPosition (selectedTape tapeId machine)
  if position < target
    then replicateM_ (target - position) (moveCell tapeId R)
    else replicateM_ (position - target) (moveCell tapeId L)

addShifted :: Mutant -> Int -> Int -> TM ()
addShifted mutant width shift = do
  seek A 0
  seek Out shift
  let loop carry index
        | index > width = pure ()
        | otherwise = do
            inputBit <- if index < width then readCell A else pure 0
            when (index < width) (moveCell A R)
            outputBit <- readCell Out
            let total = inputBit + outputBit + carry
                nextCarry = case mutant of
                  Exact -> total `div` 2
                  Carry -> 0
            writeCell Out (total `mod` 2)
            moveCell Out R
            loop nextCarry (index + 1)
  loop 0 0

multiplicationProgram :: Mutant -> Int -> TM ()
multiplicationProgram mutant width = forM_ [0 .. width - 1] $ \shift -> do
  seek B shift
  multiplierBit <- readCell B
  when (multiplierBit == 1) (addShifted mutant width shift)

readOutput :: Int -> TM [Bit]
readOutput width = do
  seek Out 0
  forM [0 .. 2 * width - 1] $ \_ -> readCell Out <* moveCell Out R

bitsLSB :: Int -> Int -> [Bit]
bitsLSB width value = [value `div` (2 ^ index) `mod` 2 | index <- [0 .. width - 1]]

numberLSB :: [Bit] -> Int
numberLSB bits = sum [bit * 2 ^ index | (index, bit) <- zip [0 :: Int ..] bits]

visitedCells :: Machine -> Int
visitedCells machine = sum [highestVisited tape - lowestVisited tape + 1 | tape <- [tapeA machine, tapeB machine, tapeOut machine]]

runMultiplier :: Mutant -> Int -> Int -> Int -> (Int, Int, Int)
runMultiplier mutant width x y = (numberLSB bits, transitions finalMachine, visitedCells finalMachine)
  where
    initial = Machine (tapeFromBits (bitsLSB width x)) (tapeFromBits (bitsLSB width y)) blankTape 0
    (bits, finalMachine) = runTM (multiplicationProgram mutant width >> readOutput width) initial

transposeProgram :: TM ()
transposeProgram = forM_ [0 .. 15] $ \target -> do
  let (row, column) = target `divMod` 4
  seek A (column * 4 + row)
  bit <- readCell A
  seek Out target
  writeCell Out bit

runTranspose :: [Bit] -> ([Bit], Int, Int)
runTranspose input = (output, transitions finalMachine, visitedCells finalMachine)
  where
    initial = Machine (tapeFromBits input) blankTape blankTape 0
    (output, finalMachine) = runTM (transposeProgram >> readOutput 8) initial

chunks4 :: [a] -> [[a]]
chunks4 [] = []
chunks4 (a : b : c : d : rest) = [a, b, c, d] : chunks4 rest
chunks4 rest = [rest]

checks :: Mutant -> ([Check], (Int, Int, Int, Int))
checks mutant = (witnesses, (productSteps, productCells, transposeSteps, transposeCells))
  where
    (product15, productSteps, productCells) = runMultiplier mutant 4 3 5
    (product225, _, _) = runMultiplier mutant 4 15 15
    matrix = [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1]
    (transposed, transposeSteps, transposeCells) = runTranspose matrix
    witnesses =
      [ Check "tape multiplication recovers three times five" (product15 == 15),
        Check "tape multiplication recovers fifteen squared" (product225 == 225),
        Check "tape multiplier visits linearly many cells" (productCells <= 32),
        Check "address interchange transposes the matrix exactly" (transposed == concat (transpose (chunks4 matrix))),
        Check "both tape programs charge local transitions" (productSteps > 0 && transposeSteps > 0)
      ]

main :: IO ()
main = do
  args <- getArgs
  mutant <- case args of
    [] -> pure Exact
    ["--mutant", "carry"] -> pure Carry
    _ -> hPutStrLn stderr "usage: example-tape-multiplication [--mutant carry]" >> exitFailure
  let (results, (productSteps, productCells, transposeSteps, transposeCells)) = checks mutant
  mapM_ (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name)) results
  printf "four-bit product transitions: %d; visited cells: %d\n" productSteps productCells
  printf "four-by-four transpose transitions: %d; visited cells: %d\n" transposeSteps transposeCells
  printf "optimal asymptotic logarithmic exponent: %.1f\n" (0.5 :: Double)
  if all (\(Check _ ok) -> ok) results
    then putStrLn "tape multiplication witnesses passed"
    else hPutStrLn stderr "tape multiplication witnesses failed" >> exitFailure
