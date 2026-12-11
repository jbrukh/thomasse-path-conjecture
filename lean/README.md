# Lean verification of version 2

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

| Section | Formal argument |
| --- | --- |
| 1–2. Setting and theorem | [Graph definitions](Thomasse/Basic.lean), [finite statement](Thomasse/AllDegrees/GraphStatement.lean) and [sharpness](Thomasse/AllDegrees/Sharpness.lean) |
| 3. Switches and endpoints | [Reachability, pairing and cardinality](Thomasse/AllDegrees/Endpoints.lean), [switches](Thomasse/AllDegrees/Switches.lean), [large support](Thomasse/AllDegrees/LargeSystem.lean) and [decomposition into paths and cycles](Thomasse/AllDegrees/Orbits.lean) |
| 4. Fixing the shortest cycles | [Strong subgraph](Thomasse/Reduction.lean), [choice of a](Thomasse/AllDegrees/Extremal.lean) and [maximizing W](Thomasse/AllDegrees/Support.lean) |
| 5. Return to a fixed prefix | [Shared degree count](Thomasse/AllDegrees/Bound.lean), [one-path bound](Thomasse/AllDegrees/LocalCounts.lean) and [return arc](Thomasse/AllDegrees/Return.lean) |
| 6. Entering the remaining cycles | [Access from F](Thomasse/AllDegrees/Access.lean), [common ends and entrance sizes](Thomasse/AllDegrees/Starts.lean), [disjointness](Thomasse/AllDegrees/CommonRoot.lean) and [predecessor degrees](Thomasse/AllDegrees/Predecessors.lean) |
| 7. Switches on two paths | [Fixed end](Thomasse/AllDegrees/Pinned.lean), [suffix transfers](Thomasse/AllDegrees/PinMoves.lean) and [two-path bound](Thomasse/AllDegrees/TwoRoot.lean) |
| 8. Counting the missing arcs | [Order of entrances](Thomasse/AllDegrees/CycleCuts.lean), [last eligible exit and marking](Thomasse/AllDegrees/Marking.lean) and [conclusion](Thomasse/AllDegrees/Main.lean) |

## Notation

A `Packing` is a one-path configuration. The list `spares` contains its cycles. A `Pinned` configuration has a second path with a fixed end. In `ReturnData`, `entries` and `exits` denote the manuscript’s sets $A$ and $Y$. The field `k` stores the prefix order $|I|$ and `b` stores $|T|-|U|$. The final marking proof writes the paper’s $k=d-a$ directly as `d-a`.

The manuscript uses paths beginning with an opening of $F$. Lean allows any initial ordering along a path that traverses exactly the vertices of $F$ first. Opening the directed cycle to end at the last vertex of that initial block gives the same entrance.

The [replay script](ReplayAllDegrees.lean) checks the dependency chain from the public graph statement. [Audit.lean](Thomasse/AllDegrees/Audit.lean) lists the main declarations and axiom checks. These checks apply to the formal statements and their proofs. The correspondence to the mathematical prose is documented above.
