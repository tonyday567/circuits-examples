# circuits-examples

Circuits programs with real fixtures and oracles:

- `example-count` counts the pinned bus-log `from` projection through bimonoid rows, in left-fold, tree, and shard shapes.
- `example-rle` run-length encodes a real ASCII file through a `Body` machine and an explicit closing tick.
- `example-divmod` computes quotient and remainder by repeated subtraction through `Knot Either`.
- `example-reach` computes transitive closure over a pinned thread graph through `Circuit.Span.composeS`.
- `example-words` counts Alice through an open/read/close/format pipeline with labelled time intervals and an enclosing total, then compares lazy, separately forced, and fused function composition.
- `example-meter` constructs a monoidal counting meter and exercises fuelled convergence. `First` and `Last` select first/latest result retention; `Sum` and lists demonstrate other folds from the same meter.
- `example-tensor-geometry` evaluates finite shared-index tensors, planar costs, local restrictions and exact cut ranks, including the little Coppersmith–Winograd comparison from *Arithmetic tensor geometry*.
- `example-euclidean-crossing` checks direct-sum cut ranks and an exact integer crossing identity from *Euclidean geometry in the asymptotic spectrum of tensors*, with separate asymptotic price calculations.
- `example-fourier-exponent` compares an exact radix-two Walsh circuit with direct matrix evaluation and computes rectangle character-table prices.
- `example-matrix-exponent` constructs the two-by-two matrix multiplication tensor and evaluates the tripod ratio nine-fourths.
- `example-tape-multiplication` multiplies through local tape transitions and exercises exact address interchange, with transition and visited-cell counts.
- `example-kleene-recursion` fixes a self-reading controller and checks its exact `Z(u) = I + F(u)` tensor identity.
- `example-succinct-cook-levin` compares direct NRAM accepting paths with verified execution traces, using bitonic address-time sorting for memory consistency.

The two tensor examples migrate their shared fixed-shape operations, independent Mat restrictions, exact rank certificates and placed prices to the sibling `circuits-spectrum` library. Their entrywise tensors and named mutants remain the migration oracle.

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
