{-# LANGUAGE OverloadedStrings #-}

module Example.BusBrowser
  ( Circle (..),
    Post (..),
    SeatStatus (..),
    SeatView (..),
    BoardState (..),
    CardView (..),
    boardBody,
    emptyBoard,
    parseStatus,
    renderBoard,
    tickBoard,
    main,
  )
where

import Chart
import Circuit.Channel (Channel (..))
import Circuit.Channel (Moore)
import Circuit.Parser.Framing (decodeRow)
import Circuit.Post qualified as CircuitPost
import Circuit.Shared (Stamped (..))
import Control.Concurrent (threadDelay)
import Control.Concurrent.Async (async)
import Control.Monad (forM, forever, unless)
import Data.IORef (atomicModifyIORef', newIORef)
import Data.List (find, sort)
import Data.Markup (RenderStyle (..), Standard (..))
import Data.Markup.Render (markdown_)
import Data.Maybe (catMaybes, fromMaybe, listToMaybe, mapMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Text.IO qualified as TIO
import Data.Time (ZonedTime, defaultTimeLocale, formatTime, getZonedTime)
import Prettychart.Server (ChartServerConfig (..), startChartServerPush)
import System.Directory (doesDirectoryExist, getHomeDirectory, listDirectory)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitFailure)
import System.FilePath (takeBaseName, (</>))
import System.IO (hPutStrLn, stderr)
import System.Process (readProcessWithExitCode)
import Text.Read (readMaybe)

data Circle = Purple | Green deriving (Eq, Show)

data Post = Post
  { postId :: Int,
    postTimestamp :: Text,
    postFrom :: Text,
    postTo :: [Text],
    postBody :: Text
  }
  deriving (Eq, Show)

decodePost :: Text -> Either Text Post
decodePost line = case decodeRow line of
  Left message -> Left message
  Right (Stamped (timestamp, identity) (CircuitPost.Post sender _ recipients _ body)) ->
    Right
      Post
        { postId = fromIntegral identity,
          postTimestamp = T.pack (formatTime defaultTimeLocale "%Y-%m-%dT%H:%M:%S" timestamp),
          postFrom = sender,
          postTo = recipients,
          postBody = body
        }

data SeatStatus = SeatStatus
  { statusCircle :: Circle,
    statusName :: Text,
    statusUnread :: Int,
    statusPostId :: Int,
    statusHeartbeat :: Maybe Text,
    statusPost :: Maybe Post
  }
  deriving (Eq, Show)

data CardView = CardView
  { cardTitle :: Text,
    cardPath :: FilePath,
    cardDeck :: Text
  }
  deriving (Eq, Show)

data SeatView = SeatView
  { seatCircle :: Circle,
    seatName :: Text,
    seatUnread :: Int,
    seatHeartbeat :: Maybe Text,
    seatPost :: Maybe Post,
    seatCard :: Maybe CardView,
    seatUnreadPosts :: [Post]
  }
  deriving (Eq, Show)

data BoardState = BoardState
  { boardSeats :: [SeatView],
    boardMessage :: Maybe Text
  }
  deriving (Eq, Show)

emptyBoard :: BoardState
emptyBoard = BoardState [] (Just "Waiting for bus status…")

boardBody :: Moore (,) BoardState (->) (Either Text [SeatView]) BoardState
boardBody = Channel (uncurry updateBoard) ((),)

updateBoard :: BoardState -> Either Text [SeatView] -> BoardState
updateBoard _ (Right seats) = BoardState seats Nothing
updateBoard previous (Left message) = previous {boardMessage = Just message}

tickBoard :: BoardState -> Either Text [SeatView] -> BoardState
tickBoard state snapshot = snd (emit boardBody (commit boardBody (state, snapshot)))

parseStatus :: Text -> Either Text [SeatStatus]
parseStatus input = go (T.lines input)
  where
    go [] = Right []
    go (line : rest)
      | isSeatRow line = do
          (circle, name, unread, postId) <- parseRow line
          let (details, remaining) = span isDetail rest
              heartbeat = T.strip . T.drop 4 <$> find ("hb:" `T.isPrefixOf`) (T.strip <$> details)
              post = case find ("log:" `T.isPrefixOf`) (T.strip <$> details) of
                Nothing -> Nothing
                Just json -> either (const Nothing) Just (decodePost (T.strip (T.drop 4 json)))
          (SeatStatus circle name unread postId heartbeat post :) <$> go remaining
      | otherwise = go rest

    isSeatRow line =
      any (`T.isPrefixOf` line) ["🟣 ", "🟢 "] && " post [#" `T.isInfixOf` line
    isDetail line = " " `T.isPrefixOf` line && not (T.null (T.strip line))

parseRow :: Text -> Either Text (Circle, Text, Int, Int)
parseRow line = case T.words line of
  [marker, name, unreadText, "post", postText] -> do
    circle <- case marker of
      "🟣" -> Right Purple
      "🟢" -> Right Green
      _ -> Left ("not a live seat row: " <> line)
    unread <- readDelimited "unread count" "(" ")" unreadText
    postId <- readDelimited "post id" "[#" "]" postText
    pure (circle, name, unread, postId)
  _ -> Left ("could not parse seat row: " <> line)

readDelimited :: Text -> Text -> Text -> Text -> Either Text Int
readDelimited label prefix suffix value =
  case T.stripPrefix prefix value >>= T.stripSuffix suffix >>= readMaybe . T.unpack of
    Just n -> Right n
    Nothing -> Left ("could not parse " <> label <> ": " <> value)

readSnapshot :: FilePath -> FilePath -> IO (Either Text [SeatView])
readSnapshot busRoot coffeeRoot = do
  (code, output, err) <- readProcessWithExitCode "free-agent" ["bus", "status", "--root", busRoot, "--depth", "2"] ""
  case code of
    ExitFailure n -> pure (Left ("free-agent bus status exited " <> T.pack (show n) <> ": " <> T.pack err))
    ExitSuccess -> case parseStatus (T.pack output) of
      Left message -> pure (Left message)
      Right statuses -> Right <$> traverse (enrichSeat busRoot coffeeRoot) statuses

enrichSeat :: FilePath -> FilePath -> SeatStatus -> IO SeatView
enrichSeat busRoot coffeeRoot status = do
  card <- case statusCircle status of
    Purple -> findSeatCard coffeeRoot (statusName status)
    Green -> pure Nothing
  unreadPosts <- readUnread busRoot (statusUnread status) (statusName status)
  pure
    SeatView
      { seatCircle = statusCircle status,
        seatName = statusName status,
        seatUnread = statusUnread status,
        seatHeartbeat = statusHeartbeat status,
        seatPost = statusPost status,
        seatCard = card,
        seatUnreadPosts = unreadPosts
      }

readUnread :: FilePath -> Int -> Text -> IO [Post]
readUnread _ count _ | count <= 0 = pure []
readUnread busRoot _ name = do
  (code, output, _) <- readProcessWithExitCode "free-agent" ["bus", "inbox", "--root", busRoot, T.unpack name] ""
  case code of
    ExitFailure _ -> pure []
    ExitSuccess ->
      pure
        [ post
        | line <- filter (not . T.null . T.strip) (T.lines (T.pack output)),
          Right post <- [decodePost line]
        ]

findSeatCard :: FilePath -> Text -> IO (Maybe CardView)
findSeatCard coffeeRoot name = do
  let loom = coffeeRoot </> "loom"
  exists <- doesDirectoryExist loom
  if not exists
    then pure Nothing
    else do
      files <- sort . filter ((== "md") . takeExtension) <$> listDirectory loom
      cards <- forM files $ \file -> do
        content <- TIO.readFile (loom </> file)
        pure (file, content)
      pure $ makeCard loom <$> find (ownsCard name . snd) cards
  where
    takeExtension file = reverse (takeWhile (/= '.') (reverse file))

    makeCard loom (file, content) =
      let path = loom </> file
          title = fromMaybe (T.pack (takeBaseName file)) (findTitle content)
          description = yamlValue "description" content
          body = cardBody content
          deck = T.intercalate "\n" (take 5 (filter (not . T.null) (description <> [title] <> body)))
       in CardView title path deck

ownsCard :: Text -> Text -> Bool
ownsCard name content = any isOwner (T.lines content)
  where
    isOwner line =
      "status:" `T.isPrefixOf` T.stripStart line
        && any (`T.isInfixOf` line) ["🟣 active", "🟡 verify"]
        && name `elem` T.words line

findTitle :: Text -> Maybe Text
findTitle content = listToMaybe [T.strip (T.drop 2 line) | line <- T.lines content, "# " `T.isPrefixOf` line]

yamlValue :: Text -> Text -> [Text]
yamlValue key content = catMaybes [T.strip . T.drop (T.length key + 1) <$> T.stripPrefix (key <> ":") (T.stripStart line) | line <- T.lines content]

cardBody :: Text -> [Text]
cardBody content =
  let section = findSection ["intent", "working", "current position", "outcome"] (T.lines content)
   in take 4 (cleanLines section)

findSection :: [Text] -> [Text] -> [Text]
findSection _ [] = []
findSection names (line : rest)
  | Just title <- T.stripPrefix "## " (T.strip line),
    T.toLower title `elem` names =
      takeWhile (not . ("## " `T.isPrefixOf`) . T.strip) rest
  | otherwise = findSection names rest

cleanLines :: [Text] -> [Text]
cleanLines = map clean . filter (not . T.null . T.strip)
  where
    clean line =
      let stripped = T.strip line
       in T.strip (fromMaybe stripped (T.stripPrefix "- " stripped))

postDeck :: Post -> Text
postDeck post =
  T.intercalate
    "\n"
    ( ["#" <> T.pack (show (postId post)) <> " · " <> postFrom post <> " → " <> recipients post, postTimestamp post]
        <> take 3 (cleanLines (T.lines (postBody post)))
    )
  where
    recipients p = case postTo p of
      [] -> "unaddressed"
      names -> T.intercalate ", " names

workName :: SeatView -> Maybe Text
workName seat = case seatCard seat of
  Just card -> Just (cardTitle card)
  Nothing -> seatPost seat >>= postWorkName

postWorkName :: Post -> Maybe Text
postWorkName post = case cleanLines (T.lines (postBody post)) of
  [] -> Nothing
  line : _ ->
    let withoutAddress = case T.breakOn ": " line of
          (address, rest)
            | "@" `T.isPrefixOf` address && not (T.null rest) -> T.drop 2 rest
          _ -> line
        cleaned = T.strip (T.dropWhile (`elem` ("✓🔵 " :: String)) withoutAddress)
        label = fromMaybe cleaned (listToMaybe (mapMaybe (`T.stripPrefix` cleaned) ["TASK — ", "DONE — ", "STATE — "]))
     in if T.null label || label == "🔵" then Nothing else Just (shorten 72 label)

shorten :: Int -> Text -> Text
shorten n text
  | T.length text <= n = text
  | otherwise = T.take (n - 1) text <> "…"

seatDeck :: SeatView -> Text
seatDeck seat = case (seatCircle seat, seatCard seat, seatPost seat) of
  (Purple, Just card, _) -> cardTitle card <> "\n" <> T.pack (cardPath card) <> "\n" <> cardDeck card
  (_, _, Just post) -> postDeck post
  _ -> fromMaybe "No deck available" (seatHeartbeat seat)

unreadDeck :: SeatView -> Text
unreadDeck seat
  | seatUnread seat == 0 = "No unread directed posts."
  | null (seatUnreadPosts seat) = T.pack (show (seatUnread seat)) <> " unread directed post(s). Detail unavailable."
  | otherwise =
      T.intercalate
        "\n\n"
        (T.pack (show (seatUnread seat)) <> " unread directed post(s)." : map postDeck (take 3 (seatUnreadPosts seat)))

renderBoard :: ZonedTime -> BoardState -> Text
renderBoard now state =
  T.concat
    [ "<style>",
      styles,
      "</style><section class=\"board\"><header><time>",
      timestamp,
      "</time></header>",
      maybe "" (\message -> "<div class=\"message\">" <> escapeHtml message <> "</div>") (boardMessage state),
      if null (boardSeats state)
        then "<p class=\"muted\">No green or purple seats.</p>"
        else T.concat (map renderSeat (boardSeats state)),
      "</section><script>",
      refreshScript,
      "</script>"
    ]
  where
    timestamp = T.pack (formatTime defaultTimeLocale "%H:%M:%S %Z" now)

refreshScript :: Text
refreshScript =
  "(()=>{const nodes=()=>[...document.querySelectorAll('.motion')];"
    <> "const snapshot=()=>new Map(nodes().map(n=>[n.dataset.motionKey,{text:n.textContent,rect:n.getBoundingClientRect()}]));"
    <> "const settle=previous=>{for(const n of nodes()){const old=previous?.get(n.dataset.motionKey);"
    <> "const entering=!old,changed=old&&old.text!==n.textContent,r=n.getBoundingClientRect();"
    <> "const dx=old?old.rect.left-r.left:0,dy=old?old.rect.top-r.top:0;"
    <> "if(!entering&&!changed&&dx===0&&dy===0)continue;"
    <> "n.style.transition='none';n.style.opacity=entering?'0':changed?'0.15':'1';"
    <> "n.style.transform=entering?'translateY(6px)':`translate(${dx}px,${dy}px)`;n.getBoundingClientRect();"
    <> "requestAnimationFrame(()=>{n.style.transition='';n.style.opacity='1';n.style.transform='';});}};"
    <> "const refresh=async()=>{if(document.querySelector('.board [title]:hover'))return;"
    <> "const previous=snapshot();const response=await fetch('/',{cache:'no-store'});const html=await response.text();"
    <> "const next=new DOMParser().parseFromString(html,'text/html').querySelector('.board');"
    <> "const current=document.querySelector('.board');if(next&&current){current.innerHTML=next.innerHTML;settle(previous);}};"
    <> "settle(null);setInterval(refresh,2000);})();"

styles :: Text
styles =
  ":root{color-scheme:dark;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}"
    <> ".board{max-width:1100px;margin:0 auto;color:#d7dce2}"
    <> "header{display:flex;justify-content:flex-end;align-items:center;margin-bottom:4px;font-size:12px}"
    <> ".muted{color:#7f8994}.message{padding:8px 12px;margin-bottom:10px;background:#482d31;border-radius:6px}"
    <> ".seat{display:grid;grid-template-columns:28px minmax(90px,.6fr) minmax(160px,2fr) 44px 70px;gap:10px;align-items:center;padding:10px 12px;border-bottom:1px solid #293139}"
    <> ".seat:hover{background:#192229}.circle{font-size:18px}.motion{display:block;width:100%;height:24px;transition:transform 700ms ease,opacity 700ms ease}.name{min-width:0}.work{color:#9aa7b2;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}"
    <> ".badge{text-align:center;border-radius:10px;background:#293641;color:#c9d6e2}.badge.empty{background:transparent;color:#596570}"
    <> ".post{color:#8ec9ee;text-align:right}[title]{cursor:help}time{color:#7f8994}"

renderSeat :: SeatView -> Text
renderSeat seat =
  "<div class=\"seat\">"
    <> tooltip "circle" (seatDeck seat) (circleText (seatCircle seat))
    <> motionText "name" (seatName seat <> ":name") (seatName seat) (Colour 0.843 0.863 0.894 1)
    <> maybe "<span class=\"work\"></span>" (\work -> motionText "work" (seatName seat <> ":work") work (Colour 0.604 0.655 0.698 1)) (workName seat)
    <> tooltip ("badge" <> if seatUnread seat == 0 then " empty" else "") (unreadDeck seat) ("(" <> T.pack (show (seatUnread seat)) <> ")")
    <> case seatPost seat of
      Nothing -> "<span></span>"
      Just post -> tooltip "post" (postDeck post) ("[#" <> T.pack (show (postId post)) <> "]")
    <> "</div>"

motionText :: Text -> Text -> Text -> Colour -> Text
motionText className key label colour =
  "<svg class=\""
    <> className
    <> " motion\" data-motion-key=\""
    <> escapeAttribute key
    <> "\" role=\"img\" aria-label=\""
    <> escapeAttribute label
    <> "\">"
    <> TE.decodeUtf8 (markdown_ Compact Xml (markupChart chart))
    <> "</svg>"
  where
    chart =
      TextChart
        (defaultTextStyle {size = 14, textAnchor = AnchorStart, color = colour})
        [(label, Point 0 (-16))]

circleText :: Circle -> Text
circleText Purple = "🟣"
circleText Green = "🟢"

tooltip :: Text -> Text -> Text -> Text
tooltip className deck body =
  "<span class=\"" <> className <> "\" title=\"" <> escapeAttribute deck <> "\">" <> escapeHtml body <> "</span>"

escapeHtml :: Text -> Text
escapeHtml = T.concatMap $ \case
  '&' -> "&amp;"
  '<' -> "&lt;"
  '>' -> "&gt;"
  '"' -> "&quot;"
  '\'' -> "&#39;"
  c -> T.singleton c

escapeAttribute :: Text -> Text
escapeAttribute = T.replace "\n" "&#10;" . escapeHtml

data Config = Config
  { configBusRoot :: FilePath,
    configCoffeeRoot :: FilePath,
    configPort :: Int,
    configOnce :: Bool,
    configSelfTest :: Bool
  }

parseArgs :: Config -> [String] -> Either String Config
parseArgs config [] = Right config
parseArgs config ("--root" : root : rest) = parseArgs (config {configBusRoot = root}) rest
parseArgs config ("--coffee" : root : rest) = parseArgs (config {configCoffeeRoot = root}) rest
parseArgs config ("--port" : value : rest) = case readMaybe value of
  Just port -> parseArgs (config {configPort = port}) rest
  Nothing -> Left ("bad port: " <> value)
parseArgs config ("--once" : rest) = parseArgs (config {configOnce = True}) rest
parseArgs config ("--self-test" : rest) = parseArgs (config {configSelfTest = True}) rest
parseArgs _ (argument : _) = Left ("unknown or incomplete argument: " <> argument)

main :: IO ()
main = do
  home <- getHomeDirectory
  let defaults = Config (home </> "coffee/bus") (home </> "coffee") 9160 False False
  args <- getArgs
  case parseArgs defaults args of
    Left message -> hPutStrLn stderr message >> exitFailure
    Right config
      | configSelfTest config -> runOracles
      | configOnce config -> do
          snapshot <- readSnapshot (configBusRoot config) (configCoffeeRoot config)
          now <- getZonedTime
          TIO.putStrLn (renderBoard now (tickBoard emptyBoard snapshot))
      | otherwise -> serve config

serve :: Config -> IO ()
serve config = do
  (send, _) <- startChartServerPush (ChartServerConfig (configPort config) Nothing)
  stateRef <- newIORef emptyBoard
  let refresh = do
        snapshot <- readSnapshot (configBusRoot config) (configCoffeeRoot config)
        now <- getZonedTime
        state <- atomicModifyIORef' stateRef $ \previous ->
          let current = tickBoard previous snapshot
           in (current, current)
        _ <- send (renderBoard now state)
        pure ()
  refresh
  _ <- async (forever (refresh >> threadDelay 1000000))
  forever (threadDelay 1000000)

runOracles :: IO ()
runOracles = do
  now <- getZonedTime
  let parsed = parseStatus fixtureStatus
      seat = fixtureSeat
      ready = tickBoard emptyBoard (Right [seat])
      retained = tickBoard ready (Left "status unavailable")
      unsafePost = (fixturePost 9) {postBody = "<script>alert(\"x\")</script>\nnext"}
      unsafeCard = CardView "<script>alert(\"work\")</script>" "/coffee/loom/unsafe.md" "unsafe deck"
      unsafeSeat = seat {seatPost = Just unsafePost, seatCard = Just unsafeCard}
      html = renderBoard now (tickBoard emptyBoard (Right [unsafeSeat]))
      checks =
        [ ("status parses live rows", fmap (map statusName) parsed == Right ["super"]),
          ("status parses latest post", fmap (map (fmap postBody . statusPost)) parsed == Right [Just "DONE — allcaps"]),
          ("circuit retains last good board", boardSeats retained == [seat] && boardMessage retained == Just "status unavailable"),
          ("purple uses card deck", T.isInfixOf "Fold protocol controls" (seatDeck seat)),
          ("work name uses card", workName seat == Just "allcaps"),
          ("unread tooltip names mail", T.isInfixOf "1 unread directed post" (unreadDeck seat)),
          ("html escapes post and work text", not (T.isInfixOf "<script>alert" html) && T.isInfixOf "&lt;script&gt;" html),
          ("TextChart renders seat text", T.isInfixOf "data-motion-key=\"super:work\"" html && T.isInfixOf "<text" html),
          ("motion transitions transform and opacity", T.isInfixOf "transition:transform 700ms ease,opacity 700ms ease" html),
          ("motion enters and fades on refresh", T.isInfixOf "requestAnimationFrame" html && T.isInfixOf "translateY(6px)" html),
          ("post anchor has summary", T.isInfixOf "title=\"#9 · coder1" html),
          ("title row is absent", not (T.isInfixOf "<strong>free-agent bus" html)),
          ("refresh preserves hovered tooltips", T.isInfixOf ".board [title]:hover" html)
        ]
  results <- mapM (runCheck now) checks
  unless (and results) exitFailure

runCheck :: ZonedTime -> (Text, Bool) -> IO Bool
runCheck _ (name, result) = do
  putStrLn ((if result then "PASS " else "FAIL ") <> T.unpack name)
  pure result

fixtureStatus :: Text
fixtureStatus =
  T.unlines
    [ "🟣 1 ⚫ 2 | last [#178]",
      "🟣 super (1) post [#178]",
      "    hb: working 2026-11-20T05:24:54Z pid=3559",
      "    cursor: 177",
      "    log: {\"id\":178,\"ts\":\"2026-11-20T05:26:35\",\"from\":\"coder1\",\"channel\":null,\"to\":[\"super\"],\"thread\":[153],\"body\":\"DONE — allcaps\"}",
      "⚫ coder1 (0) post [#179]"
    ]

fixturePost :: Int -> Post
fixturePost n = Post n "2026-11-20T05:26:35" "coder1" ["super"] "DONE — allcaps\nInterface exposed\nChecks passed"

fixtureSeat :: SeatView
fixtureSeat =
  SeatView
    { seatCircle = Purple,
      seatName = "super",
      seatUnread = 1,
      seatHeartbeat = Just "working",
      seatPost = Just (fixturePost 178),
      seatCard = Just (CardView "allcaps" "/coffee/loom/allcaps.md" "Fold protocol controls\nOne typed interface"),
      seatUnreadPosts = [fixturePost 178]
    }
