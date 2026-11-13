{-# LANGUAGE RebindableSyntax #-}

-- | Exact free-word decoding into Klein-bottle cover paths.
--
-- Each generator occurrence owns a rational bend. Decoding is a 'foldMap'
-- into paths transported by the semidirect-product deck action.
module Example.Klein
  ( Letter (..),
    Occurrence (..),
    SignedWord (..),
    Normal (..),
    Frame (..),
    Decoded (..),
    RelationBends (..),
    SurfaceFailure (..),
    SurfaceSpan (..),
    SurfaceSample (..),
    CoefficientPair,
    CoverPoint,
    CoverPath,
    BoundaryValues,
    identityNormal,
    multiplyNormal,
    normalForm,
    deckAction,
    quotientProjection,
    positivePath,
    generatorPath,
    generatorPoles,
    appendDecoded,
    independentProduct,
    decode,
    syntaxChu,
    geometryChu,
    chuMorphism,
    kleinSource,
    kleinTarget,
    kleinSurface,
    tiedBends,
    validateKleinSurface,
    surfaceSpan,
    main,
  )
where

import Circuit.Chu (ChuMorphism (..), ChuObj (..), chuLaw)
import Circuit.Linear (Lolli (..))
import Circuit.Machine (Poles (..), close)
import Circuit.Span (Span, companionSpan, conjointSpan, pairs, presentS)
import NumHask.Prelude
import NumHask.Space.Path
import NumHask.Space.Point
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import Prelude qualified as P

-- | The four signed generators. 'A' is vertical; 'B' is horizontal and flips
-- the vertical frame.
data Letter = A | AInv | B | BInv
  deriving (Eq, Show)

-- | One generator occurrence and its independent bend parameter.
data Occurrence = Occurrence
  { occurrenceLetter :: Letter,
    occurrenceBend :: Rational
  }
  deriving (Eq, Show)

-- | Free signed words. Concatenation retains every occurrence without
-- syntactic cancellation.
newtype SignedWord = SignedWord
  { occurrences :: [Occurrence]
  }
  deriving (Eq, Show)

instance Semigroup SignedWord where
  SignedWord u <> SignedWord v = SignedWord (u <> v)

instance Monoid SignedWord where
  mempty = SignedWord []

-- | The normal form @a^m b^n@ in Z-semidirect-Z.
data Normal = Normal
  { verticalPower :: Integer,
    horizontalPower :: Integer
  }
  deriving (Eq, Show)

identityNormal :: Normal
identityNormal = Normal zero zero

-- | @(m1,n1)(m2,n2) = (m1 + (-1)^n1 m2, n1+n2)@.
multiplyNormal :: Normal -> Normal -> Normal
multiplyNormal (Normal m1 n1) (Normal m2 n2) =
  Normal (m1 + paritySign n1 * m2) (n1 + n2)

letterNormal :: Letter -> Normal
letterNormal = \case
  A -> Normal one zero
  AInv -> Normal (negate one) zero
  B -> Normal zero one
  BInv -> Normal zero (negate one)

-- | Recompute a word's normal form from its letters, independently of the
-- decoder's transported frame.
normalForm :: SignedWord -> Normal
normalForm =
  foldl' (\g -> multiplyNormal g . letterNormal . occurrenceLetter) identityNormal
    . occurrences

paritySign :: (Multiplicative a, Subtractive a) => Integer -> a
paritySign n = if P.even n then one else negate one

-- | A deck frame records the normal form and whether its horizontal power
-- flips the vertical frame.
data Frame = Frame
  { frameNormal :: Normal,
    frameFlipped :: Bool
  }
  deriving (Eq, Show)

frameFor :: Normal -> Frame
frameFor g@(Normal _ n) = Frame g (P.odd n)

type CoverPoint = Point Rational

type CoverPath = Path CoverPoint

-- | A cover path and its deck frame at the path endpoint.
data Decoded = Decoded
  { decodedPath :: CoverPath,
    decodedFrame :: Frame
  }
  deriving (Eq, Show)

origin :: CoverPoint
origin = Point zero zero

midpoint :: Rational
midpoint = one :% (one + one)

integerRatio :: Integer -> Rational
integerRatio n = n :% one

-- | The independent deck action
-- @(m,n) . (x,y) = (x+n, (-1)^n y + m)@.
deckAction :: Normal -> CoverPoint -> CoverPoint
deckAction (Normal m n) (Point x y) =
  Point (x + integerRatio n) (paritySign n * y + integerRatio m)

-- | Project into the unit-square quotient by reducing the horizontal
-- coordinate first, with its parity determining the vertical flip.
quotientProjection :: CoverPoint -> CoverPoint
quotientProjection (Point x y) =
  Point (fractionalPart x) (fractionalPart (paritySign turns * y))
  where
    turns = floorRatio x

fractionalPart :: Rational -> Rational
fractionalPart r = r - integerRatio (floorRatio r)

floorRatio :: Rational -> Integer
floorRatio r =
  let n :% d = reduce (numerator r) (denominator r)
   in n `P.div` d

-- | Positive generators have two exact linear pieces, including at zero bend.
-- 'A' runs from @(0,0)@ to @(0,1)@; 'B' runs from @(0,0)@ to @(1,0)@.
positivePath :: Letter -> Rational -> Either PathError CoverPath
positivePath base bend = case base of
  A -> pathFromVertices [origin, Point bend midpoint, Point zero one]
  B -> pathFromVertices [origin, Point midpoint bend, Point one zero]
  AInv -> positivePath A bend
  BInv -> positivePath B bend

reverseAtOrigin :: CoverPath -> CoverPath
reverseAtOrigin p = mapPath (\q -> q - pathEnd p) (reversePath p)

-- | Inverse generators reverse and recenter their positive cover paths.
generatorPath :: Letter -> Rational -> Either PathError CoverPath
generatorPath letter bend = case letter of
  A -> positivePath A bend
  B -> positivePath B bend
  AInv -> reverseAtOrigin <$> positivePath A bend
  BInv -> reverseAtOrigin <$> positivePath B bend

-- | Factor generator construction through memoryless 'Poles'. Both write legs
-- construct the same cover path; 'emit' attaches that letter's deck frame.
generatorPoles ::
  Letter ->
  Poles (Either PathError CoverPath) (->) Rational (Either PathError Decoded)
generatorPoles letter =
  Poles
    (generatorPath letter)
    (generatorPath letter)
    (fmap (\p -> Decoded p (frameFor (letterNormal letter))))

emptyDecoded :: Decoded
emptyDecoded = Decoded (constantPath origin) (frameFor identityNormal)

-- | Append the second path after transport by the first decoded frame.
appendDecoded :: Decoded -> Decoded -> Either PathError Decoded
appendDecoded = appendDecodedWith deckAction

appendDecodedWith ::
  (Normal -> CoverPoint -> CoverPoint) ->
  Decoded ->
  Decoded ->
  Either PathError Decoded
appendDecodedWith transport (Decoded p (Frame gu _)) (Decoded q (Frame gv _)) = do
  pq <- appendPaths p (mapPath (transport gu) q)
  pure (Decoded pq (frameFor (multiplyNormal gu gv)))

-- | The oracle mutant changes only the geometric transport: horizontal deck
-- translation remains, but its vertical frame flip is dropped.
dropFlipDeckAction :: Normal -> CoverPoint -> CoverPoint
dropFlipDeckAction (Normal m n) (Point x y) =
  Point (x + integerRatio n) (y + integerRatio m)

newtype Transported = Transported
  { runTransported :: Either PathError Decoded
  }

instance Semigroup Transported where
  Transported u <> Transported v = Transported $ do
    du <- u
    dv <- v
    appendDecoded du dv

instance Monoid Transported where
  mempty = Transported (Right emptyDecoded)

decodeOccurrence :: Occurrence -> Transported
decodeOccurrence (Occurrence letter bend) =
  Transported (close (generatorPoles letter) bend)

-- | Decode by 'foldMap'. The empty word is the constant path at the origin;
-- word concatenation stacks occurrence parameters and transports path pieces.
decode :: SignedWord -> Either PathError Decoded
decode = runTransported . foldMap decodeOccurrence . occurrences

-- | Decode with the dropped-flip transport, retaining the same generator
-- segments and normal-form frame so the endpoint oracle isolates the defect.
decodeWithoutFlip :: SignedWord -> Either PathError Decoded
decodeWithoutFlip = foldl' step (Right emptyDecoded) . occurrences
  where
    step prefix occurrence = do
      p <- prefix
      q <- runTransported (decodeOccurrence occurrence)
      appendDecodedWith dropFlipDeckAction p q

-- | Independent product oracle. Only the decoded paths are read; both deck
-- transformations and the result frame come from fresh word normal forms.
independentProductWith ::
  (SignedWord -> Either PathError Decoded) ->
  SignedWord ->
  SignedWord ->
  Either PathError Decoded
independentProductWith decoder u v = do
  du <- decoder u
  dv <- decoder v
  let gu = normalForm u
      gv = normalForm v
  pq <- appendPaths (decodedPath du) (mapPath (deckAction gu) (decodedPath dv))
  pure (Decoded pq (frameFor (multiplyNormal gu gv)))

independentProduct :: SignedWord -> SignedWord -> Either PathError Decoded
independentProduct = independentProductWith decode

-- | The shared Chu negative carrier: integer coefficients @(p,q)@.
type CoefficientPair = (Integer, Integer)

-- | Syntax pairing @p*m+q*n@ uses the independent normal form @(m,n)@.
syntaxChu :: ChuObj (,) Integer (->) SignedWord CoefficientPair
syntaxChu = ChuObj $ \(w, (p, q)) ->
  let Normal m n = normalForm w
   in p * m + q * n

-- | Geometry pairing uses the decoded cover endpoint @(x,y)=(n,m)@ in the
-- explicit order @p*y+q*x@. All admitted words have lattice endpoints; the
-- separate frame/parity oracle checks that fact rather than hiding it here.
geometryChu :: ChuObj (,) Integer (->) Decoded CoefficientPair
geometryChu = ChuObj $ \(d, (p, q)) ->
  let Point x y = pathEnd (decodedPath d)
   in p * floorRatio y + q * floorRatio x

-- | The checked decoder is total on every signed word: each generator has a
-- nonempty path and deck transport aligns every append by construction.
decodeForChu :: SignedWord -> Decoded
decodeForChu w = case decode w of
  Right d -> d
  Left e -> P.error ("decodeForChu: impossible signed-word path error: " <> show e)

chuMorphismWith ::
  (CoefficientPair -> CoefficientPair) ->
  ChuMorphism (,) Integer (->) SignedWord CoefficientPair Decoded CoefficientPair
chuMorphismWith = ChuMorphism decodeForChu

-- | Decoding forward and identity on coefficient pairs backward.
chuMorphism :: ChuMorphism (,) Integer (->) SignedWord CoefficientPair Decoded CoefficientPair
chuMorphism = chuMorphismWith P.id

badBackwardChu :: ChuMorphism (,) Integer (->) SignedWord CoefficientPair Decoded CoefficientPair
badBackwardChu = chuMorphismWith (\(p, q) -> (q, p))

coefficientBasis :: [CoefficientPair]
coefficientBasis = [(one, zero), (zero, one)]

neutral :: Letter -> Occurrence
neutral letter = Occurrence letter zero

ab, ba, aInverseB :: SignedWord
ab = SignedWord [neutral A, neutral B]
ba = SignedWord [neutral B, neutral A]
aInverseB = SignedWord [neutral AInv, neutral B]

signedLetters :: [Letter]
signedLetters = [A, AInv, B, BInv]

neutralWordsOfLength :: Int -> [SignedWord]
neutralWordsOfLength 0 = [mempty]
neutralWordsOfLength n =
  [ SignedWord (neutral letter : rest)
  | letter <- signedLetters,
    SignedWord rest <- neutralWordsOfLength (n - 1)
  ]

-- | Every signed word of lengths zero through six: 1+4+...+4^6 = 5461.
neutralWords :: [SignedWord]
neutralWords = concatMap neutralWordsOfLength [0 .. 6]

bentU, bentV, bentW :: SignedWord
bentU = SignedWord [Occurrence B (one :% 3), Occurrence AInv (negate one :% 5)]
bentV = SignedWord [Occurrence A (2 :% 7), Occurrence BInv midpoint]
bentW =
  SignedWord
    [ Occurrence A (negate one :% 3),
      Occurrence B (one :% 5),
      Occurrence AInv (one :% 7)
    ]

emptyConstant :: Bool
emptyConstant = case decode mempty of
  Right d ->
    pathSegmentCount (decodedPath d) == zero
      && pathStart (decodedPath d) == origin
      && pathEnd (decodedPath d) == origin
      && decodedFrame d == frameFor identityNormal
  Left _ -> False

abBaDistinct :: Bool
abBaDistinct = case (decode ab, decode ba) of
  (Right x, Right y) -> ab /= ba && decodedPath x /= decodedPath y
  _ -> False

balancedRelation :: Bool
balancedRelation = case (decode ba, decode aInverseB) of
  (Right x, Right y) ->
    let expected = Point one (negate one)
        px = decodedPath x
        py = decodedPath y
     in ba /= aInverseB
          && decodedPath x /= decodedPath y
          && pathStart px == origin
          && pathStart py == origin
          && pathEnd px == expected
          && pathEnd py == expected
          && normalForm ba == Normal (negate one) one
          && normalForm aInverseB == normalForm ba
          && quotientProjection (pathEnd px) == quotientProjection (pathEnd py)
  _ -> False

inverseLetter :: Letter -> Letter
inverseLetter = \case
  A -> AInv
  AInv -> A
  B -> BInv
  BInv -> B

inverseReversal :: Bool
inverseReversal = all reverseMatches [(A, one :% 4), (B, negate one :% 3)]
  where
    reverseMatches (letter, bend) =
      generatorPath (inverseLetter letter) bend
        == fmap reverseAtOrigin (positivePath letter bend)

aaInverseNonconstant :: Bool
aaInverseNonconstant =
  normalForm word == identityNormal
    && case decode word of
      Right d ->
        let p = decodedPath d
            vertices = pathVertices p
         in pathSegmentCount p == 4
              && pathStart p == origin
              && pathEnd p == origin
              && vertices == reverse vertices
      Left _ -> False
  where
    bend = one :% 3
    word = SignedWord [Occurrence A bend, Occurrence AInv bend]

transportedProducts :: Bool
transportedProducts = all (uncurry agrees) products
  where
    agrees u v = decode (u <> v) == independentProduct u v
    products =
      [ (mempty, ab),
        (ab, mempty),
        (ab, ba),
        (ba, aInverseB),
        (bentU, bentV),
        (bentV, bentW),
        (SignedWord [neutral A, neutral AInv], bentU)
      ]

transportedAssociativity :: Bool
transportedAssociativity = case (decode bentU, decode bentV, decode bentW) of
  (Right u, Right v, Right w) ->
    let left = appendDecoded u v >>= \uv -> appendDecoded uv w
        right = appendDecoded v w >>= appendDecoded u
     in left == right && decode ((bentU <> bentV) <> bentW) == left
  _ -> False

parameterStacking :: Bool
parameterStacking =
  occurrences (bentU <> bentV) == occurrences bentU <> occurrences bentV
    && case decode (bentU <> bentV) of
      Right d ->
        pathSegmentCount (decodedPath d)
          == 2 * length (occurrences bentU <> occurrences bentV)
      Left _ -> False

frameEvidenceWords :: [SignedWord]
frameEvidenceWords = neutralWords <> [bentU, bentV, bentW, aaInv]
  where
    aaInv = SignedWord [neutral A, neutral AInv]

frameEvidence :: Bool
frameEvidence = length neutralWords == 5461 && all matches frameEvidenceWords
  where
    matches w = case decode w of
      Right d ->
        let p = decodedPath d
            Point x y = pathEnd p
            g@(Normal m n) = normalForm w
            Frame fg flipped = decodedFrame d
         in pathStart p == origin
              && fg == g
              && x == integerRatio n
              && y == integerRatio m
              && flipped == P.odd n
      Left _ -> False

polesEvidence :: Bool
polesEvidence =
  j bend == k bend && close poles bend == e (j bend)
  where
    bend = one :% 4
    poles = generatorPoles A
    Poles j k e = poles

parametricADirect :: (Rational, Rational) -> Either PathError CoverPoint
parametricADirect (bend, t) = generatorPath A bend >>= samplePath t

parametricACurried :: Rational -> Rational -> Either PathError CoverPoint
parametricACurried = curryL parametricADirect

parametricARoundtrip :: (Rational, Rational) -> Either PathError CoverPoint
parametricARoundtrip = uncurryL parametricACurried

lolliEvidence :: Bool
lolliEvidence = all roundtrip [(one :% 4, one :% 3), (negate one :% 2, one)]
  where
    roundtrip bt = parametricARoundtrip bt == parametricADirect bt

-- | Independent bends for @(b,a)@ on the left and @(a^-1,b)@ on the right.
data RelationBends = RelationBends
  { sourceBBend :: Rational,
    sourceABend :: Rational,
    targetAInverseBend :: Rational,
    targetBBend :: Rational
  }
  deriving (Eq, Show)

kleinSource :: RelationBends -> SignedWord
kleinSource bends =
  SignedWord
    [ Occurrence B (sourceBBend bends),
      Occurrence A (sourceABend bends)
    ]

kleinTarget :: RelationBends -> SignedWord
kleinTarget bends =
  SignedWord
    [ Occurrence AInv (targetAInverseBend bends),
      Occurrence B (targetBBend bends)
    ]

-- | Reuse the two generator parameters on both sides. This is a diagonal in
-- the four-parameter relation, not a definition of the general relation.
tiedBends :: Rational -> Rational -> RelationBends
tiedBends b a = RelationBends b a a b

kleinSurfaceWith ::
  (SignedWord -> Either PathError Decoded) ->
  RelationBends ->
  Either PathError (Surface CoverPoint)
kleinSurfaceWith decoder bends = do
  left <- decoder (kleinSource bends)
  right <- decoder (kleinTarget bends)
  makeSurface
    (constantPath origin)
    (decodedPath right)
    (constantPath (pathEnd (decodedPath left)))
    (decodedPath left)

-- | The balanced surface @H@ has source @ba@ at @s=0@ and target @a^-1b@ at
-- @s=1@. Its bottom and top are constant at the common cover endpoints.
kleinSurface :: RelationBends -> Either PathError (Surface CoverPoint)
kleinSurface = kleinSurfaceWith decode

-- Keep an invalid mutant surface inspectable without hiding the constructor
-- side condition that the independent oracle is expected to catch first.
uncheckedKleinSurfaceWith ::
  (SignedWord -> Either PathError Decoded) ->
  RelationBends ->
  Either PathError (Surface CoverPoint)
uncheckedKleinSurfaceWith decoder bends = do
  left <- decoder (kleinSource bends)
  right <- decoder (kleinTarget bends)
  pure
    Surface
      { surfaceBottom = constantPath origin,
        surfaceRight = decodedPath right,
        surfaceTop = constantPath (pathEnd (decodedPath left)),
        surfaceLeft = decodedPath left
      }

quarterGrid :: [Rational]
quarterGrid = [zero, one :% 4, midpoint, 3 :% 4, one]

quarterPoints :: [(Rational, Rational)]
quarterPoints = [(s, t) | s <- quarterGrid, t <- quarterGrid]

-- | Named surface-oracle failures. The first two compare freshly supplied
-- decodings before the surface's own constructor predicates are consulted.
data SurfaceFailure
  = IndependentCoverStarts CoverPoint CoverPoint
  | IndependentCoverEndpoints CoverPoint CoverPoint
  | SurfaceValidation PathError
  | SurfaceSampleError (Rational, Rational) PathError
  | IndependentPathError Boundary Rational PathError
  | IndependentBoundaryMismatch Boundary Rational CoverPoint CoverPoint
  | SideNotConstant Boundary Rational CoverPoint CoverPoint
  | SideNotBasepoint Boundary Rational CoverPoint CoverPoint
  deriving (Eq, Show)

-- | Check 'validateSurface', then exercise the full quarter-grid. Vertical
-- boundaries are compared with freshly decoded paths; horizontal boundaries
-- must be constant in the cover and project to the quotient basepoint.
validateKleinSurface ::
  Surface CoverPoint ->
  Decoded ->
  Decoded ->
  Either SurfaceFailure ()
validateKleinSurface surface left right
  | pathStart leftPath /= origin || pathStart rightPath /= origin =
      Left (IndependentCoverStarts (pathStart leftPath) (pathStart rightPath))
  | pathEnd leftPath /= pathEnd rightPath =
      Left (IndependentCoverEndpoints (pathEnd leftPath) (pathEnd rightPath))
  | otherwise = case validateSurface surface of
      Left e -> Left (SurfaceValidation e)
      Right () -> do
        traverse_ (uncurry sampleAt) quarterPoints
        traverse_ checkVertical quarterGrid
        traverse_ checkHorizontal quarterGrid
  where
    leftPath = decodedPath left
    rightPath = decodedPath right

    sampleAt s t = case sampleSurface s t surface of
      Left e -> Left (SurfaceSampleError (s, t) e)
      Right p -> Right p

    independentSample boundary t path = case samplePath t path of
      Left e -> Left (IndependentPathError boundary t e)
      Right p -> Right p

    require failure actual expected
      | actual == expected = Right ()
      | otherwise = Left (failure actual expected)

    checkVertical t = do
      actualLeft <- sampleAt zero t
      expectedLeft <- independentSample LeftBoundary t leftPath
      require (IndependentBoundaryMismatch LeftBoundary t) actualLeft expectedLeft
      actualRight <- sampleAt one t
      expectedRight <- independentSample RightBoundary t rightPath
      require (IndependentBoundaryMismatch RightBoundary t) actualRight expectedRight

    checkHorizontal s = do
      bottomPoint <- sampleAt s zero
      require (SideNotConstant BottomBoundary s) bottomPoint origin
      require (SideNotBasepoint BottomBoundary s) (quotientProjection bottomPoint) origin
      topPoint <- sampleAt s one
      require (SideNotConstant TopBoundary s) topPoint (pathEnd leftPath)
      require (SideNotBasepoint TopBoundary s) (quotientProjection topPoint) origin

validateFreshSurface ::
  (SignedWord -> Either PathError Decoded) ->
  RelationBends ->
  Surface CoverPoint ->
  Either SurfaceFailure ()
validateFreshSurface decoder bends surface = do
  left <- case decoder (kleinSource bends) of
    Left e -> Left (SurfaceValidation e)
    Right d -> Right d
  right <- case decoder (kleinTarget bends) of
    Left e -> Left (SurfaceValidation e)
    Right d -> Right d
  validateKleinSurface surface left right

-- | One exact rational sample and its four boundary projections. Keeping the
-- coordinates and fill in the apex prevents the span reading from collapsing
-- the surface to a pair of endpoint observations.
data SurfaceSample = SurfaceSample
  { sampleCoordinates :: (Rational, Rational),
    sampleFill :: CoverPoint,
    sampleBottom :: CoverPoint,
    sampleRight :: CoverPoint,
    sampleTop :: CoverPoint,
    sampleLeft :: CoverPoint
  }
  deriving (Eq, Show)

type BoundaryValues = (CoverPoint, CoverPoint, CoverPoint, CoverPoint)

boundaryValues :: SurfaceSample -> BoundaryValues
boundaryValues x = (sampleBottom x, sampleRight x, sampleTop x, sampleLeft x)

-- | A finite graph reading with one shared 25-point apex. Each companion and
-- conjoint retains all four boundary maps; 'presentS' is used only for its
-- faithful same-pairs presentation, not as a homotopy proof.
data SurfaceSpan = SurfaceSpan
  { retainedSurface :: Surface CoverPoint,
    retainedApex :: [SurfaceSample],
    companionView :: Span SurfaceSample BoundaryValues,
    conjointView :: Span BoundaryValues SurfaceSample,
    presentedCompanion :: Span SurfaceSample BoundaryValues
  }

surfaceSpan :: Surface CoverPoint -> Either PathError SurfaceSpan
surfaceSpan surface = do
  apex <- traverse sample quarterPoints
  let companion = companionSpan apex boundaryValues
  pure
    SurfaceSpan
      { retainedSurface = surface,
        retainedApex = apex,
        companionView = companion,
        conjointView = conjointSpan apex boundaryValues,
        presentedCompanion = presentS companion
      }
  where
    sample (s, t) = do
      fill <- sampleSurface s t surface
      bottomPoint <- sampleSurface s zero surface
      rightPoint <- sampleSurface one t surface
      topPoint <- sampleSurface s one surface
      leftPoint <- sampleSurface zero t surface
      pure (SurfaceSample (s, t) fill bottomPoint rightPoint topPoint leftPoint)

demonstrationBends :: RelationBends
demonstrationBends =
  RelationBends (one :% 5) (negate one :% 7) (one :% 3) (negate one :% 11)

demonstrationTied :: RelationBends
demonstrationTied = tiedBends (sourceBBend demonstrationBends) (sourceABend demonstrationBends)

surfaceEvidence :: Bool
surfaceEvidence = all valid [demonstrationBends, demonstrationTied]
  where
    valid bends = case kleinSurface bends of
      Left _ -> False
      Right surface -> validateFreshSurface decode bends surface == Right ()

parameterDiagonalEvidence :: Bool
parameterDiagonalEvidence =
  occurrences (kleinSource demonstrationBends)
    == [Occurrence B (sourceBBend demonstrationBends), Occurrence A (sourceABend demonstrationBends)]
    && occurrences (kleinTarget demonstrationBends)
      == [Occurrence AInv (targetAInverseBend demonstrationBends), Occurrence B (targetBBend demonstrationBends)]
    && kleinSurface demonstrationTied
      == kleinSurface (tiedBends (sourceBBend demonstrationBends) (sourceABend demonstrationBends))
    && kleinSurface demonstrationTied /= kleinSurface demonstrationBends

spanEvidence :: Bool
spanEvidence = all retains [demonstrationBends, demonstrationTied]
  where
    retains bends = case kleinSurface bends of
      Left _ -> False
      Right surface -> case surfaceSpan surface of
        Left _ -> False
        Right reading ->
          let apex = retainedApex reading
              graph = fmap (\x -> (x, boundaryValues x)) apex
              reverseGraph = fmap (\x -> (boundaryValues x, x)) apex
           in retainedSurface reading == surface
                && length apex == length quarterPoints
                && pairs (companionView reading) == graph
                && pairs (conjointView reading) == reverseGraph
                && pairs (presentedCompanion reading) == graph
                && all (retainsFill surface) apex

    retainsFill surface x =
      uncurry sampleSurface (sampleCoordinates x) surface == Right (sampleFill x)

reversedBoundaryFailure :: Either SurfaceFailure ()
reversedBoundaryFailure = case kleinSurface demonstrationBends of
  Left e -> Left (SurfaceValidation e)
  Right surface ->
    let reversed = surface {surfaceLeft = reversePath (surfaceLeft surface)}
     in validateFreshSurface decode demonstrationBends reversed

reversedBoundaryEvidence :: Bool
reversedBoundaryEvidence = reversedBoundaryFailure == Left (SurfaceValidation MisalignedSurface)

dropFlipFailure :: Either SurfaceFailure ()
dropFlipFailure = case uncheckedKleinSurfaceWith decodeWithoutFlip demonstrationBends of
  Left e -> Left (SurfaceValidation e)
  Right surface -> validateFreshSurface decodeWithoutFlip demonstrationBends surface

dropFlipEvidence :: Bool
dropFlipEvidence =
  dropFlipFailure
    == Left (IndependentCoverEndpoints (Point one one) (Point one (negate one)))
    && quotientEndpointsAgree
    && quarterGridSeparates
  where
    quotientEndpointsAgree = case ( decodeWithoutFlip (kleinSource demonstrationBends),
                                    decodeWithoutFlip (kleinTarget demonstrationBends)
                                  ) of
      (Right left, Right right) ->
        quotientProjection (pathEnd (decodedPath left)) == origin
          && quotientProjection (pathEnd (decodedPath right)) == origin
      _ -> False

    quarterGridSeparates = case (kleinSurface demonstrationBends, uncheckedKleinSurfaceWith decodeWithoutFlip demonstrationBends) of
      (Right lawful, Right dropped) ->
        let s = midpoint
            t = 3 :% 4
            lawfulSample = sampleSurface s t lawful
            droppedSample = sampleSurface s t dropped
         in fmap quotientProjection lawfulSample == Right (Point (19 :% 28) (9 :% 44))
              && fmap quotientProjection droppedSample == Right (Point (19 :% 28) (31 :% 44))
              && lawfulSample /= droppedSample
      _ -> False

chuObservationWords :: [SignedWord]
chuObservationWords =
  neutralWords
    <> [ bentU,
         bentV,
         bentW,
         kleinSource demonstrationBends,
         kleinTarget demonstrationBends
       ]

-- | The Chu adjoint law is exactly endpoint-versus-normal-form plus the
-- backward coefficient map. Frame and parity evidence stays in its own witness.
chuEvidence :: Bool
chuEvidence = length neutralWords == 5461 && all wordLaw chuObservationWords
  where
    wordLaw w = all (chuLaw syntaxChu geometryChu chuMorphism w) coefficientBasis

-- | Replace the exact transported occurrence chain by one segment sampled
-- globally from its endpoints. This retains endpoints but forgets factorization.
globalResampleProduct :: SignedWord -> SignedWord -> Either PathError Decoded
globalResampleProduct u v = do
  d <- independentProduct u v
  vertices <- traverse (\t -> samplePath t (decodedPath d)) [zero, one]
  p <- pathFromVertices vertices
  pure d {decodedPath = p}

globalResamplePair :: (SignedWord, SignedWord)
globalResamplePair = (ab, ba)

globalResampleCounterexample :: String
globalResampleCounterexample = case (lawful, resampled) of
  (Right x, Right y) ->
    "u=ab, v=ba; exact factorization has "
      <> show (pathSegmentCount (decodedPath x))
      <> " segments, global resampling has "
      <> show (pathSegmentCount (decodedPath y))
      <> "; resampled vertices="
      <> show (pathVertices (decodedPath y))
  _ -> "unexpected path error while constructing u=ab, v=ba"
  where
    (u, v) = globalResamplePair
    lawful = decode (u <> v)
    resampled = globalResampleProduct u v

withSuffixes :: [a] -> [(a, [a])]
withSuffixes [] = []
withSuffixes (x : xs) = (x, xs) : withSuffixes xs

-- | This decoder changes only A's internal bend, and only by reading whether
-- that occurrence's suffix is nonempty. Prefix transport cannot see the change.
decodeContextual :: SignedWord -> Either PathError Decoded
decodeContextual = runTransported . foldMap decodeWithSuffix . withSuffixes . occurrences
  where
    decodeWithSuffix (occurrence, suffix) = decodeOccurrence (change occurrence)
      where
        change (Occurrence A bend)
          | not (null suffix) = Occurrence A (bend + one)
        change o = o

contextualPair :: (SignedWord, SignedWord)
contextualPair = (SignedWord [neutral A], SignedWord [neutral B])

contextualCounterexample :: String
contextualCounterexample = case (direct, factorized) of
  (Right x, Right y) ->
    "u=A, v=B; A's suffix is nonempty only in u<>v; direct vertices="
      <> show (pathVertices (decodedPath x))
      <> "; independently factorized vertices="
      <> show (pathVertices (decodedPath y))
  _ -> "unexpected path error while constructing u=A, v=B"
  where
    (u, v) = contextualPair
    direct = decodeContextual (u <> v)
    factorized = independentProductWith decodeContextual u v

equipmentVerdict :: String
equipmentVerdict =
  unlines
    [ "EQUIPMENT VERDICT · exact finite Span reading; no faithful Q/sealQ homotopy square",
      "  tight · deck transport, quotient projection, rational path/surface sampling, four boundary maps, and ordinary Lolli currying are plain maps",
      "  loose · companion/conjoint/presentS spans retain the finite apex; Poles only factors generator construction, and no Body/OpticBody square is claimed",
      "  carrier/junction · a span apex map preserves its legs; presentS preserves the boundary graph with apex up to isomorphism; fuseQ/sealQ compose or hide tick junctions, not surface boundaries",
      "  forgets · endpoint pairs or a fused tick forget the interior fill, four boundary equations, occurrence bends, transported segments, and deck frame",
      "  mismatch · the homotopy has a two-parameter fill and four boundary maps; Q/sealQ has emit/absorb legs around a hidden residual, and this data supplies no residual presentation or homotopy square",
      "  non-proofs · refinesS, residual sliding, equal endpoints, and Lolli currying do not supply the missing cartesian homotopy/equipment witness"
    ]

invalidRejection :: Bool
invalidRejection =
  (pathFromVertices [] :: Either PathError CoverPath) == Left EmptyPath
    && appendPaths (constantPath origin) (constantPath (Point one zero)) == Left MisalignedPaths
    && samplePath (one :% zero) (constantPath origin) == Left ZeroDenominator

data Witness = Witness String Bool String

witnesses :: [Witness]
witnesses =
  [ Witness "empty constant" emptyConstant "zero segments at the origin",
    Witness "ab/ba distinction" abBaDistinct "free words and decoded paths differ",
    Witness "balanced relation" balancedRelation "ba and a^-1b run (0,0)->(1,-1), distinctly, with equal quotient endpoints",
    Witness "inverse path reversal" inverseReversal "a and b inverses reverse and recenter non-neutral bends",
    Witness "aa^-1 out-and-back" aaInverseNonconstant "identity normal form retains four nonconstant segments",
    Witness "transported foldMap" transportedProducts "7 products match independent normal-form deck transport",
    Witness "transported associativity" transportedAssociativity "nonuniform bends preserve both exact associations",
    Witness "parameter-list stacking" parameterStacking "occurrence bends append and all generator segments remain",
    Witness "frame parity" frameEvidence (show (length frameEvidenceWords) <> " words (including " <> show (length neutralWords) <> " neutral) match cover endpoints and horizontal flip parity"),
    Witness "Poles close" polesEvidence "init and commit duplicate; close runs init then emit",
    Witness "Lolli roundtrip" lolliEvidence "curryL/uncurryL preserve two parametric generator samples",
    Witness "Chu adjoint observations" chuEvidence (show (length neutralWords) <> " neutral words of lengths 0..6 plus " <> show (length chuObservationWords - length neutralWords) <> " nonuniform words, each probed with (1,0) and (0,1)"),
    Witness "balanced surface quarter-grid" surfaceEvidence "general and tied surfaces pass validateSurface, independent decodings, and 25 exact grid samples",
    Witness "tied parameter diagonal" parameterDiagonalEvidence "the two-bend diagonal is distinct from the general four-bend relation",
    Witness "finite exact span" spanEvidence "25-sample apex, fill, and four boundaries survive companion/conjoint/presentS graph views",
    Witness "reverse-boundary rejection" reversedBoundaryEvidence (show reversedBoundaryFailure),
    Witness "drop-flip rejection" dropFlipEvidence (show dropFlipFailure <> "; quotient endpoints agree but H(1/2,3/4) separates them"),
    Witness "invalid rejection" invalidRejection "EmptyPath, MisalignedPaths and ZeroDenominator are named errors"
  ]

runWitness :: Witness -> IO Bool
runWitness (Witness name ok detail) = do
  putStrLn ((if ok then "PASS " else "FAIL ") <> name <> " · " <> detail)
  pure ok

data Mutant = ReverseBoundary | DropFlip | GlobalResample | Contextual | BadBackward
  deriving (Eq, Show)

mutantName :: Mutant -> String
mutantName = \case
  ReverseBoundary -> "reverse-boundary"
  DropFlip -> "drop-flip"
  GlobalResample -> "global-resample"
  Contextual -> "contextual"
  BadBackward -> "bad-backward"

parseMutant :: [String] -> Either String (Maybe Mutant)
parseMutant [] = Right Nothing
parseMutant ["--mutant", name] = case name of
  "reverse-boundary" -> Right (Just ReverseBoundary)
  "drop-flip" -> Right (Just DropFlip)
  "global-resample" -> Right (Just GlobalResample)
  "contextual" -> Right (Just Contextual)
  "bad-backward" -> Right (Just BadBackward)
  _ -> Left ("unknown mutant: " <> name)
parseMutant _ = Left "usage: example-klein [--mutant reverse-boundary|drop-flip|global-resample|contextual|bad-backward]"

data MutantReport = MutantReport String String

mutantReport :: Mutant -> Maybe MutantReport
mutantReport ReverseBoundary = case reversedBoundaryFailure of
  Left e ->
    Just
      ( MutantReport
          "surface boundaries"
          (show e <> "; left boundary of ba was reversed at bends=" <> show demonstrationBends)
      )
  Right () -> Nothing
mutantReport DropFlip = case dropFlipFailure of
  Left e -> Just (MutantReport "independent cover transport" (show e))
  Right () -> Nothing
mutantReport GlobalResample
  | decode (u <> v) /= globalResampleProduct u v =
      Just (MutantReport "exact transported free-word factorization" globalResampleCounterexample)
  | otherwise = Nothing
  where
    (u, v) = globalResamplePair
mutantReport Contextual
  | decodeContextual (u <> v) /= independentProductWith decodeContextual u v =
      Just (MutantReport "suffix-independent transported free-word factorization" contextualCounterexample)
  | otherwise = Nothing
  where
    (u, v) = contextualPair
mutantReport BadBackward
  | not (chuLaw syntaxChu geometryChu badBackwardChu ba query) =
      Just
        ( MutantReport
            "Chu adjoint law"
            ( "word=ba, query=(1,0), backward swaps it to "
                <> show (chuBackward badBackwardChu query)
                <> "; geometry="
                <> show geometryValue
                <> ", syntax="
                <> show syntaxValue
            )
        )
  | otherwise = Nothing
  where
    query = (one, zero)
    geometryValue = chuPair geometryChu (chuForward badBackwardChu ba, query)
    syntaxValue = chuPair syntaxChu (ba, chuBackward badBackwardChu query)

runMutant :: Mutant -> IO ()
runMutant mutant = case mutantReport mutant of
  Just (MutantReport law counterexample) -> do
    hPutStrLn stderr ("🔴 MUTANT " <> mutantName mutant <> " · FAIL " <> law)
    hPutStrLn stderr ("  counterexample: " <> counterexample)
    exitFailure
  Nothing -> putStrLn ("🟢 MUTANT " <> mutantName mutant <> " unexpectedly satisfied its target law")

runDefault :: IO ()
runDefault = do
  results <- traverse runWitness witnesses
  putStr equipmentVerdict
  if and results
    then putStrLn ("🟢 " <> show (length results) <> " Klein witnesses passed")
    else putStrLn "🔴 Klein witness failure" >> exitFailure

main :: IO ()
main = do
  args <- getArgs
  case parseMutant args of
    Left e -> hPutStrLn stderr ("🔴 " <> e) >> exitFailure
    Right Nothing -> runDefault
    Right (Just mutant) -> runMutant mutant
