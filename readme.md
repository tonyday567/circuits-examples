# circuits-examples

Circuits programs with real fixtures and oracles:

- `example-count` counts the pinned bus-log `from` projection through bimonoid rows, in left-fold, tree, and shard shapes.
- `example-rle` run-length encodes a real ASCII file through a `Body` machine and an explicit closing tick.
- `example-divmod` computes quotient and remainder by repeated subtraction through `Knot Either`.
- `example-fit` trains a toy 1→2→1 tanh network with a local finite-difference Adam loop and checks that loss decreases, the forward pass is finite, and losses are non-negative.
- `example-words` counts Alice through an open/read/close/format pipeline with labelled time intervals and an enclosing total, then compares lazy, separately forced, and fused function composition.
- `example-meter` constructs a monoidal counting meter and exercises fuelled convergence. `First` and `Last` select first/latest result retention; `Sum` and lists demonstrate other folds from the same meter.
- `example-bus-browser` renders and exercises the live bus browser through the circuits, parser and free-agent interfaces.
- `example-net-plain` writes the same `Net` without the `Syntax` layer sum — `runP`, `asFreeTraceP`, `widenP`, one interpreter per target — and compares four paired terms against the library. It is the explanation of what the signature sum buys and what it costs.
- `example-turtles` asks what a channel is and answers "turtles all the way down": arrow, then channel, then a container read as a coalgebra, then `seal` closing it to a function. Each level is eliminated by an ordinary function, and `tape` / the `uncons` loop / `mapAccumL` agree on every sample.
- `example-pipes` asks what a channel is beside `pipes`: a `Body` is the lockstep core of a `Pipe`, with `await` and `yield` as its two legs. Forward, a channel reads as `Pipe i o (State s) ()` (the channel is the state), as a `Producer` (emit leg) and as a `Consumer` (commit leg); reverse, one pipe cycle reads back as a step by walking the pipe constructors, and a pipe that awaits twice per yield comes back as `Nothing`.

`example-count-law` is an additional oracle rather than another example. It checks every count shape against an independent tally and against every other shape on a three-token literal.

Words is the canonical `Circuit.Meter` pipeline example. Its output includes nondeterministic timings; its oracle checks successful execution.

The meter example owns the pedagogic `count` and `converge` implementations. Convergence checks init as iteration one, emits once on success, and reports fuel or input exhaustion locally without adding an error API to `Circuit.Meter`.

Build and run the complete oracle suite from this directory:

```bash
cabal build all
cabal run circuits-examples-axioma
```

The runner resolves each executable with `cabal list-bin`, runs all passing cases and named mutants, and exits non-zero if any result contradicts its expectation. Individual commands are listed in `app/circuits-examples-axioma.hs`.

The deterministic `input/` fixtures were recovered from `~/machina/circuits-machina`. `input/alice.md` came from `~/machina/circuits-meter-machina`; those source fixtures remain untouched. Arithmetic-tensor-geometry and computational-tensor examples live in the sibling `numhask-atg` package.
