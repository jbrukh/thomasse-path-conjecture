# An elementary proof of Thomassé’s directed path conjecture

Jake Brukhman · [arXiv preprint, 2612.09406](https://arxiv.org/abs/2612.09406) · [First posted version](https://arxiv.org/abs/2612.09406v1)

This is the official **version 2** branch. It contains the [revised manuscript](main.tex) and its [Lean 4 proof](lean/README.md). The arXiv links above refer to the publicly posted preprint.

## The theorem

Every finite nonempty oriented graph of minimum outdegree at least $d\ge 1$ contains a directed path of length $2d$. The path visits $2d+1$ distinct vertices.

The bound is sharp. Place $2d+1$ vertices in a circle and direct an arc from each vertex to the next $d$ vertices clockwise. The path in clockwise order visits every vertex, so no longer path is possible.

## What changed in version 2

The proof counts reachable path ends with one or two starts. Keeping a prefix fixed forces a return arc. The last step marks entrances in cyclic order and finds a single vertex that misses too many vertices of the remaining cycles. This replaces the interval count in the [first version](https://arxiv.org/abs/2612.09406v1).

## Reading and checking the proof

- [Manuscript source](main.tex) includes the switch diagram and bibliography. Run `pdflatex -halt-on-error main.tex` twice to resolve the references.
- [Lean proof guide](lean/README.md) maps the sections to formal statements. From the repository root, run `sh lean/verify.sh` with [elan](https://github.com/leanprover/elan) installed.
- [Independent check](lean/IndependentCheck.md) explains how to replay the exported proof in Nanoda.
- [Mathlib statement](mathlib/README.md) gives the result for a digraph on an arbitrary finite vertex type.
