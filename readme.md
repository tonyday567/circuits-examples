# circuits-examples

Five circuits programs with real fixtures and oracles that fail when their mechanism is removed:

- `example-count` counts the pinned bus-log `from` projection through bimonoid rows, in left-fold, tree, and shard shapes.
- `example-rle` run-length encodes a real ASCII file through a `Body` machine and an explicit closing tick.
- `example-divmod` computes quotient and remainder by repeated subtraction through `Knot Either`.
- `example-reach` computes transitive closure over a pinned thread graph through `Circuit.Span.composeS`.
- `example-klein` decodes the Klein bottle's free signed word into exact rational cover paths and checks the balanced relation `ba ≃ a⁻¹b` against an independent semidirect-product normal form, with surface validation, Chu observations, and six named mutants. It tests one construction from Karen Sargsyan, *Functorial Neural Architectures from Higher Inductive Types*, [arXiv:2603.16123](https://arxiv.org/abs/2603.16123) (cached at `~/other/external/sargsyan2026-functorial-neural-architectures.pdf`); the precise negative equipment boundary is part of the witness output.

`example-count-law` is an oracle, not a fifth example. It checks every count shape against an independent tally and against every other shape on a three-token literal.

Build and run the complete oracle suite from this directory:

```bash
cabal build all
cabal run circuits-examples-axioma
```

The runner resolves each executable with `cabal list-bin`, runs all passing cases and named mutants, and exits non-zero if any result contradicts its expectation. Individual commands are listed in `~/coffee/loom/circuits-examples.md`.

The `input/` files are the exact fixtures recovered from `~/machina/circuits-machina`; the source package there remains untouched. This repository carries the recovered sources and their oracle suite.
