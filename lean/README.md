# Lean verification of version 3

[An elementary proof of Thomassé’s directed path conjecture](https://arxiv.org/abs/2612.09406) by Jake Brukhman

The standalone project uses Lean 4.19.0 and its standard library. With [elan](https://github.com/leanprover/elan) installed, run the following command from this directory.

```sh
sh verify.sh
```

The script builds the project with warnings treated as errors, checks for proof placeholders and new axioms, and reports the axioms used by the main results. It then checks that the proof of the finite graph statement depends on the revised lemmas and replays the imported project declarations in Lean’s kernel. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [IndependentCheck.md](IndependentCheck.md) for the separate check in Nanoda.

## Statements

[GraphStatement.statement](Thomasse/AllDegrees/GraphStatement.lean) takes a Boolean adjacency matrix on a nonempty finite vertex set. It assumes a zero diagonal, no pair of opposite arcs and at least $d\ge 1$ ones in every row. It produces an injective map from the $2d+1$ path positions to the vertices, with an arc from each position to the next. The same file includes an example with minimum indegree zero.

[Main.lean](Thomasse/AllDegrees/Main.lean) gives the proof for a relation restricted to a finite list of vertices, then derives the exact length and finite matrix forms. [Sharpness.lean](Thomasse/AllDegrees/Sharpness.lean) checks the cyclic tournament, the explicit spanning path and the impossibility of a longer path.

## Guide to the manuscript

This directory verifies the shorter argument in the [version 3 manuscript](../main.tex). The theorem and sharpness statements are unchanged from [version 2](https://github.com/jbrukh/thomasse-path-conjecture/tree/v2).

| Manuscript | Lean proof |
| --- | --- |
| §2. Switches and endpoints | [Configurations](Thomasse/AllDegrees/Configurations.lean), [switches](Thomasse/AllDegrees/Switches.lean) and the [pairing of ends and targets](Thomasse/AllDegrees/Endpoints.lean) |
| Lemma 2. Endpoint bound | [The count](Thomasse/AllDegrees/Bound.lean) and [the fixed-start form](Thomasse/AllDegrees/LocalCounts.lean) |
| §3. Large configurations and the choice of $W$ | [Existence and threshold](Thomasse/AllDegrees/Large.lean) and [closure on $W$](Thomasse/AllDegrees/Support.lean) |
| Lemma 3. Return arc | [The cycle bound and the single application of the endpoint bound after trimming](Thomasse/AllDegrees/Return.lean) |
| §4. Two ways into the cycles | [A single longest exterior path $D$ and its first entry into $W$](Thomasse/AllDegrees/Access.lean) |
| Lemma 4. Entrance counts | [Sizes of the two neighborhoods](Thomasse/AllDegrees/Starts.lean) and [missing arcs at cycle predecessors](Thomasse/AllDegrees/Predecessors.lean) |
| Lemma 5. Common ends | [Common ends](Thomasse/AllDegrees/Starts.lean) and [disjointness](Thomasse/AllDegrees/CommonRoot.lean) |
| §5. Lemma 6. Order of the entrances | [The two segments](Thomasse/AllDegrees/Pinned.lean), [the exchange of starts](Thomasse/AllDegrees/PinMoves.lean), [the count on their concatenation](Thomasse/AllDegrees/TwoRoot.lean) and [the cyclic order](Thomasse/AllDegrees/CycleCuts.lean) |
| Final pairing | [One missed vertex per discarded pair](Thomasse/AllDegrees/Marking.lean) and [the conclusion](Thomasse/AllDegrees/Main.lean) |

### How to read the proof terms

A `Packing` is the path and disjoint cycles of Definition 1. The cycle list is `spares`. The proof of `degreeBound` counts positions on a path. Its parameter `roots` is empty for the opening argument with $a=2$, contains one start for the return arc and common-end arguments, and contains both starts for the last count. The result is written as $2d_S(h)+3\le |S|+a+|\mathrm{roots}|$.

In `ReturnData`, the formal field `k` is $|W|-b$ and the formal field `b` is $b-|U|$, where the manuscript uses $b=2d-a$. The manuscript's $k=d-a$ appears directly as `d-a` in the last argument. The sets `entries` and `exits` are the outneighbors in $U$ of the ends of $D$ and $P$, respectively.

Lean stores $KH$ as its two segments in `Pinned`, with a proof of the joining arc. The path used by the count is `Pinned.joined`. The fixed vertex is the end of $K$. The switch into $M$ in $(LM)H$ is `Pinned.transferSuffix`. Its new initial segment is $HM$. The final induction in `marking` removes one vertex on each side at every step, including when no predecessor hits the chosen entrance.

The [replay script](ReplayAllDegrees.lean) checks that the public graph theorem depends on these arguments. [Audit.lean](Thomasse/AllDegrees/Audit.lean) lists the main declarations and axiom checks. Lean checks the formal proofs. This guide explains their correspondence with the manuscript.
