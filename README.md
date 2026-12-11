# An elementary proof of Thomassé’s directed path conjecture

Jake Brukhman · [arXiv preprint, 2612.09406](https://arxiv.org/abs/2612.09406) · [First posted version](https://arxiv.org/abs/2612.09406v1)

**Version 3 · 11 December 2026** includes the [revised manuscript](main.tex) and its [Lean 4 proof](lean/README.md). The arXiv links above refer to the posted preprint. [Version 2](https://github.com/jbrukh/thomasse-path-conjecture/tree/v2) remains available.

## The theorem

Every finite nonempty oriented graph of minimum outdegree at least $d\ge 1$ contains a directed path of length $2d$. The path visits $2d+1$ distinct vertices.

The bound is sharp. Place $2d+1$ vertices in a circle and direct an arc from each vertex to the next $d$ vertices clockwise. The path in clockwise order visits every vertex, so no longer path is possible.

## What changed in version 3

The proof now has five lemmas. A single endpoint count gives a large configuration, forces a return arc after trimming the path, and controls the cyclic order of the entrances. The two entrance sets are the outneighbors of two path ends on the remaining cycles. In the final step, each discarded pair forces a different missing arc from the same vertex.

## Reading and checking the proof

- [Manuscript source](main.tex) includes the switch diagram and bibliography. Run `pdflatex -halt-on-error main.tex` twice to resolve the references.
- [Lean proof guide](lean/README.md) maps the sections to formal statements. From the repository root, run `sh lean/verify.sh` with [elan](https://github.com/leanprover/elan) installed.
- [Independent check](lean/IndependentCheck.md) explains how to replay the exported proof in Nanoda.
- [Mathlib statement](mathlib/README.md) gives the result for a digraph on an arbitrary finite vertex type.
