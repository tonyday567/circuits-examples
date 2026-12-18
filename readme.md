# circuits-examples

Circuits programs with real fixtures and oracles:

- `example-count` counts the pinned bus-log `from` projection through bimonoid rows, in left-fold, tree, and shard shapes.
- `example-rle` run-length encodes a real ASCII file through a `Body` machine and an explicit closing tick.
- `example-divmod` computes quotient and remainder by repeated subtraction through `Knot Either`.
- `example-reach` computes transitive closure over a pinned thread graph through `Circuit.Span.composeS`.
- `example-words` counts Alice through an open/read/close/format pipeline with labelled time intervals and an enclosing total, then compares lazy, separately forced, and fused function composition.
- `example-meter` constructs a monoidal counting meter and exercises fuelled convergence. `First` and `Last` select first/latest result retention; `Sum` and lists demonstrate other folds from the same meter.
- `example-tensor-geometry` evaluates finite shared-index tensors, planar costs, local restrictions and exact cut ranks, including the little Coppersmith–Winograd comparison from *Arithmetic tensor geometry*.
- `example-interpolation` evaluates and multiplies exact sparse polynomials, recovers product coefficients from samples at 0, 1 and -1, and uses the same Lagrange maps to reconstruct the binary addition tensor.
- `example-planar-geometry` evaluates overflow-safe spectral smooth maxima, entropy-optimal weights, transport and copying bounds, detour gains and the optimal normalized heavy-wire triangle placements from *Arithmetic tensor geometry*.
- `example-two-error` validates exact dyadic and divisible decompositions, constructs Chapter 8's rank-one identity impostor, and checks the modulo-two and numerical cut-rank bounds.
- `example-arithmetic-transfer` covers Chapters 9–11: finite planar capacity, modular thresholds and grids, exact signed-permutation averages, quadratic traces, transfer decompositions and uniform-certificate budgets.
- `example-slice-rank` evaluates Chapter 12's finite arithmetic slice-rank bound, exact conjugate transfer and encoded diagonal counterexample, including the book's `d = 2^40` finite estimate.
- `example-applications` covers Chapters 14–15's explicit inspection, repeated-block, parity and hidden-position tensors, exact local restrictions, shared-label gains, abc margins and toy parameter contradictions.
- `example-value` covers Chapter 16's sparse value tensors, exact rational and prime-field label ranks, masked-digit gains, normalized excess and degree-pressure bounds.
- `example-filtration` covers Chapter 17's vanishing-order means and truncations, fixed-line bounds, exact line and hyperbola orbit factors, and bidegree evaluation-grid ranks.
- `example-tensor-functionals` evaluates quantum functionals on exact published moment polytopes and fixed-support Strassen approximations for W, GHZ and Coppersmith–Winograd tensors against frozen SciPy oracles.
- `example-adelic` checks rational product-formula values, primitive tensor heights, Smith-factor comparison, local advantages and placewise-choice budgets against independent Python `Decimal` expectations, including both finite and infinite `diag(1,p^m)` measurements.
- `example-abc` checks coprime sums, exact radicals and logarithmic qualities against independent Python `Decimal` expectations, and retains the effective theorem's six-level threshold symbolically.
- `example-exponential-ring` checks canonical free exponential-ring laws, keeps Terza's two quotient relations nonzero freely, and verifies both under their complex interpretation.
- `example-asymptotic-restriction` screens quantum-function inequalities in both directions, certifying the GHZ/W obstruction and T10/T11 incomparability while reporting an unobstructed finite sample as inconclusive.
- `example-beal` reproduces the bounded perfect-power search in Lemma 2.1 of *Beal's conjecture and primes of order three*. The default uses an independently checked small bound; `--full` runs the published bound below 2^57.
- `example-spectral-height` evaluates the same paper's two frequency profiles, exact scalar contacts, archimedean kernels and logarithmic height-offset identities through `NumHask.ATG.Measurement`.
- `example-euclidean-crossing` checks direct-sum cut ranks and an exact integer crossing identity from *Euclidean geometry in the asymptotic spectrum of tensors*, with separate asymptotic price calculations.
- `example-fourier-exponent` compares an exact radix-two Walsh circuit with direct matrix evaluation and computes rectangle character-table prices.
- `example-matrix-exponent` constructs the two-by-two matrix multiplication tensor and evaluates the tripod ratio nine-fourths.
- `example-tape-multiplication` multiplies through local tape transitions and exercises exact address interchange, with transition and visited-cell counts.
- `example-kleene-recursion` fixes a self-reading controller and checks its exact `Z(u) = I + F(u)` tensor identity.
- `example-succinct-cook-levin` compares direct NRAM accepting paths with verified execution traces, using bitonic address-time sorting for memory consistency.

The tensor examples migrate their shared fixed-shape operations, independent Mat restrictions, exact rank certificates, placed prices and spectral functionals to the sibling `numhask-atg` library. Their entrywise tensors, exact fixtures and named mutants remain the migration oracle.

`example-count-law` is an additional oracle rather than another example. It checks every count shape against an independent tally and against every other shape on a three-token literal.

Words is the canonical `Circuit.Meter` pipeline example. Its output includes nondeterministic timings; its oracle checks successful execution.

The meter example owns the pedagogic `count` and `converge` implementations. Convergence checks init as iteration one, emits once on success, and reports fuel or input exhaustion locally without adding an error API to `Circuit.Meter`.

Build and run the complete oracle suite from this directory:

```bash
cabal build all
cabal run circuits-examples-axioma
```

The runner resolves each executable with `cabal list-bin`, runs all passing cases and named mutants, and exits non-zero if any result contradicts its expectation. Individual commands are listed in `app/circuits-examples-axioma.hs`.

The deterministic `input/` fixtures were recovered from `~/machina/circuits-machina`. `input/alice.md` came from `~/machina/circuits-meter-machina`; those source fixtures remain untouched.
