{-# LANGUAGE RebindableSyntax #-}

module Example.Oracle
  ( Oracles,
    parseOracles,
    near,
  )
where

import Data.List (isPrefixOf)
import NumHask.Prelude
import Text.Read (readMaybe)

type Oracles = [(String, Double)]

parseOracles :: String -> Either String Oracles
parseOracles input = traverse parseLine meaningful
  where
    meaningful = filter (\line -> not (null line) && not ("#" `isPrefixOf` line)) (lines input)
    parseLine line = case words line of
      [key, value] -> case readMaybe value of
        Just number -> Right (key, number)
        Nothing -> Left ("invalid oracle value: " <> line)
      _ -> Left ("invalid oracle line: " <> line)

near :: Double -> Double -> Bool
near x y = abs (x - y) < 2e-8
