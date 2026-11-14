-- | Word counting with labelled pipeline intervals and an enclosing total.
--
-- The observation state travels beside the payload. Explicit forcing keeps
-- evaluation in the interval being examined; the comparison at the end shows
-- how forcing separate stages changes both attribution and fusion.
module Example.Words
  ( wordPipeline,
    wordCount,
    separateStages,
    separateStagesForced,
    fusedStage,
    lineExperiment,
    main,
  )
where

import Circuit.Category (K (..), (.>))
import Circuit.Meter (Nanos, TimePipeline, carry, carryT, clock, lap, laps, start, stop)
import Circuit.Syntax (Syntax (Lift), eval)
import Circuit.Trace (FreeTrace)
import Circuit.Traced (trace)
import Control.DeepSeq (force)
import Control.Exception (evaluate)
import Data.Bool (bool)
import Data.Char (toLower)
import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Ord (Down (..))
import Numeric (showFFloat)
import System.IO (Handle, IOMode (ReadMode), hClose, hGetLine, hIsEOF, openFile)

splitWords :: String -> [String]
splitWords = words

lowerWords :: [String] -> [String]
lowerWords = map (map toLower)

noEmpties :: [String] -> [String]
noEmpties = filter (not . null)

insertCount :: Map String Int -> String -> Map String Int
insertCount m w = Map.insertWith (+) w (1 :: Int) m

foldCounts :: [String] -> Map String Int -> Map String Int
foldCounts = flip (foldl' insertCount)

fmtTable :: Map String Int -> String
fmtTable = unlines . map fmt . take 5 . sortOn (Down . snd) . Map.toList
  where
    fmt (w, c) = w <> ": " <> show c

openf :: FreeTrace t (K IO) FilePath Handle
openf = Lift (K (`openFile` ReadMode))

post :: K IO (Handle, a) a
post = K $ \(h, a) -> hClose h >> pure a

forceMap :: K IO (Handle, Map String Int) (Handle, Map String Int)
forceMap = K $ \(h, m) -> do
  !m' <- evaluate (force m)
  pure (h, m')

formatfForced :: FreeTrace t (K IO) (Map String Int) String
formatfForced = Lift (K (evaluate . force . fmtTable))

readAndCount :: FreeTrace Either (K IO) Handle (Handle, Map String Int)
readAndCount = trace (Lift (K step))
  where
    step (Left (h, acc)) =
      hIsEOF h
        >>= bool
          ( hGetLine h >>= \line ->
              let ws = splitWords line
                  ls = lowerWords ws
                  ns = noEmpties ls
                  acc' = foldCounts ns acc
               in pure (Left (h, acc'))
          )
          (pure (Right (h, acc)))
    step (Right h) =
      pure (Left (h, Map.empty))

wordPipeline :: FreeTrace (,) (K IO) FilePath (String, TimePipeline)
wordPipeline =
  start clock
    .> carryT (openf :: FreeTrace (,) (K IO) FilePath Handle)
    .> lap clock "opened"
    .> carryT readAndCount
    .> carry forceMap
    .> lap clock "read"
    .> carry post
    .> lap clock "closed"
    .> carryT (formatfForced :: FreeTrace (,) (K IO) (Map String Int) String)
    .> lap clock "format"
    .> stop clock "total"

wordCount :: FilePath -> IO ()
wordCount path = do
  (output, ws) <- runK (eval wordPipeline) path
  putStr output
  putStrLn ""
  putStrLn "interval timings:"
  mapM_ (\(name, ts) -> putStrLn $ "  " <> name <> ": " <> fmtMs (sum ts)) $ Map.toList (laps ws)

separateStages :: FreeTrace (,) (K IO) String ([String], TimePipeline)
separateStages =
  start clock
    .> carry (K (pure . splitWords))
    .> lap clock "split"
    .> carry (K (pure . lowerWords))
    .> lap clock "lower"
    .> carry (K (pure . noEmpties))
    .> carry (K (evaluate . force))
    .> stop clock "sep"

separateStagesForced :: FreeTrace (,) (K IO) String ([String], TimePipeline)
separateStagesForced =
  start clock
    .> carry (K (pure . splitWords))
    .> carry (K (evaluate . force))
    .> lap clock "split"
    .> carry (K (pure . lowerWords))
    .> carry (K (evaluate . force))
    .> lap clock "lower"
    .> carry (K (pure . noEmpties))
    .> carry (K (evaluate . force))
    .> lap clock "filter"
    .> stop clock "sep"

fusedStage :: FreeTrace (,) (K IO) String ([String], TimePipeline)
fusedStage =
  start clock
    .> carry (K (pure . noEmpties . lowerWords . splitWords))
    .> carry (K (evaluate . force))
    .> stop clock "fus"

lineExperiment :: String -> IO ()
lineExperiment line = do
  putStrLn "\n--- function-composition experiment ---"
  let wordsPerRun = 100000
      longLine = unwords (replicate wordsPerRun line)
  (_, wsSep) <- runK (eval separateStages) longLine
  (_, wsSepF) <- runK (eval separateStagesForced) longLine
  (_, wsFus) <- runK (eval fusedStage) longLine
  putStrLn $ "input words: " <> show wordsPerRun
  putStrLn "separate (lazy, force at end):"
  printLaps wsSep
  putStrLn "separate (force after each stage):"
  printLaps wsSepF
  putStrLn "fused (single force):"
  printLaps wsFus

printLaps :: TimePipeline -> IO ()
printLaps ws = mapM_ (\(name, ts) -> putStrLn $ "  " <> name <> ": " <> fmtMs (sum ts)) $ Map.toList (laps ws)

fmtMs :: Nanos -> String
fmtMs n =
  let ms = fromIntegral n / 1_000_000 :: Double
   in if ms < 0.001 then "<0.001ms" else showFFloat (Just 3) ms "ms"

main :: IO ()
main = do
  wordCount "input/alice.md"
  lineExperiment "The quick brown fox jumps over the lazy dog"
