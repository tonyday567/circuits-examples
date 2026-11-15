# circuits-examples

Six circuits programs with real fixtures and oracles, plus a body zoo:

- `example-count` counts the pinned bus-log `from` projection through bimonoid rows, in left-fold, tree, and shard shapes.
- `example-rle` run-length encodes a real ASCII file through a `Body` machine and an explicit closing tick.
- `example-divmod` computes quotient and remainder by repeated subtraction through `Knot Either`.
- `example-reach` computes transitive closure over a pinned thread graph through `Circuit.Span.composeS`.
- `example-words` counts Alice through an open/read/close/format pipeline with labelled time intervals and an enclosing total, then compares lazy, separately forced, and fused function composition.
- `example-meter` constructs a monoidal counting meter and exercises fuelled convergence. `First` and `Last` select first/latest result retention; `Sum` and lists demonstrate other folds from the same meter.

- `example-body-zoo` is the Body zoo: the alternative leg shapes — `FoldBody`, `TheseBody`, `EitherBody`, `LensBody`, `OpticBody`, `ProfunctorBody`, `Cell`/`MealyT`, and the `Q`/`*Q` junction — with their fuses, the optic and `BiK` bridges, the cross-lane conversions, and the six-row repl taxonomy beside them. It shows how each alternative fuses to `Step` and what each one costs; the laws and the counterexamples travel with the code as that program's oracle.

`example-count-law` is an additional oracle, not a seventh example. It checks every count shape against an independent tally and against every other shape on a three-token literal.

Words is the canonical `Circuit.Meter` pipeline example. Its output includes nondeterministic timings; its oracle checks successful execution, while `circuits-meter-axioma` pins the deterministic lap and total semantics.

The meter example owns the pedagogic `count` and `converge` implementations. Convergence checks init as iteration one, emits once on success, and reports fuel or input exhaustion locally without adding an error API to `Circuit.Meter`.

Build and run the complete oracle suite from this directory:

```bash
cabal build all
cabal run circuits-examples-axioma
```

The runner resolves each executable with `cabal list-bin`, runs all passing cases and named mutants, and exits non-zero if any result contradicts its expectation. Individual commands are listed in `~/coffee/loom/circuits-examples.md`.

The deterministic `input/` fixtures were recovered from `~/machina/circuits-machina`. `input/alice.md` came from `~/machina/circuits-meter-machina`; those source fixtures remain untouched.
