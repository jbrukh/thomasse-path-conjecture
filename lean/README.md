# Verify Thomassé’s directed path conjecture

The paper proves that every finite nonempty oriented graph of minimum outdegree at least `d ≥ 1` contains a simple directed path with exactly `2d` arcs. The figure and bibliography are included in the TeX file. To rebuild it from the repository root, run `pdflatex -halt-on-error main.tex` twice. [Read the paper](../thomasse-all-degrees.pdf) · [TeX source](../main.tex)

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
cd lean
sh verify.sh
```

Elan selects Lean 4.19.0 from `lean-toolchain`. The proof uses the Lean standard library. The script builds the sources with warnings treated as errors, checks the axiom reports, and replays the compiled proof terms through Lean’s kernel. A successful run ends with the number of replayed declarations and confirmation of the theorem and its sharpness.

[Main.lean](Thomasse/AllDegrees/Main.lean) contains three statements. `thomasse` gives a directed path of length at least `2*d`, and `thomasseExact` gives one of length exactly `2*d`. In `finitePath`, the graph is a Boolean adjacency matrix. Its conclusion gives `2*d+1` distinct vertices with an arc between consecutive vertices. [Sharpness.lean](Thomasse/AllDegrees/Sharpness.lean) constructs the extremal cyclic tournaments.

The graph-statement check derives the theorem with separate hypotheses for looplessness and the absence of opposite arcs and with outdegree given by a row sum. It also applies the result to a seven-vertex graph with missing pairs and minimum indegree zero. The verification command checks both declarations. [Graph-statement check](Thomasse/AllDegrees/GraphStatement.lean)

The [audit](Thomasse/AllDegrees/Audit.lean) reports the axiom dependencies. The verifier permits `propext`, `Classical.choice`, and `Quot.sound`. The proof can also be checked with a separate Rust implementation of the type checker. [Independent verification instructions](IndependentCheck.md)

## Following the paper in Lean

The successor of a vertex is an `Option V`. A value `some y` means that the next vertex is `y`, and `none` means that the successor is undefined. On the covered vertex set this happens exactly at the path ends.

| Paper | Lean declarations |
|---|---|
| Theorem 1 and sharpness | [`thomasse`, `thomasseExact`, `finitePath`](Thomasse/AllDegrees/Main.lean) · [`cyclicRow`, `cyclicSpanningPath`, `sharpness`](Thomasse/AllDegrees/Sharpness.lean) |
| Lemma 2. Moving the end and counting ends in `R` | [`EndFamily.release`, `imageInvariant`, `countEnds`](Thomasse/AllDegrees/Endpoints.lean) |
| Lemma 3. Lower bounds on extra heads | [`orientationRows`](Thomasse/AllDegrees/Rows.lean) |
| Lemma 4. Consecutive positions | [`positionIdentity`, `freeWindow`](Thomasse/AllDegrees/Positions.lean) · [`EndFamily.overlapOutside`](Thomasse/AllDegrees/Endpoints.lean) |
| Lemma 5. A cover of more than `2*d` vertices | [`largePacking`](Thomasse/AllDegrees/Orbits.lean) |
| Lemma 6. Reserving the shortest cycles and confining the ends | [`selectThreshold`](Thomasse/AllDegrees/PackingBounds.lean) · [`reserveCycles`, `ReservedSupport.confined`](Thomasse/AllDegrees/Support.lean) · [`ReservedSupport.noCover`](Thomasse/AllDegrees/Prefix.lean) |
| Lemma 7. The reference path and the bound on the shortest cycle | [`ReservedSupport.referenceBounds`](Thomasse/AllDegrees/Prefix.lean) |
| Lemma 8. Extra heads in the last `a` positions | [`extraSuffix`](Thomasse/AllDegrees/ExtraHeads.lean) · [`markedPath`](Thomasse/AllDegrees/MarkedPath.lean) · [`freeWindow`](Thomasse/AllDegrees/Positions.lean) |
| Lemma 9. Return to the fixed prefix | [`earlyOverlap`](Thomasse/AllDegrees/Positions.lean) · [`ReturnData`, `counterexampleReturn`](Thomasse/AllDegrees/Return.lean) |
| Lemma 10. Outneighbors of a common end | [`ReturnData.commonHeads`](Thomasse/AllDegrees/Starts.lean) |
| Lemma 11. Entrance sizes and predecessor outdegrees | [`ReturnData.entrySize`, `exitSize`](Thomasse/AllDegrees/Starts.lean) · [`ReturnData.predecessorDegree`](Thomasse/AllDegrees/Predecessors.lean) |
| Lemma 12. Bounds and equality cases for extra heads | [`singleWitnessBounds`, `allOverlaps`](Thomasse/AllDegrees/LocalCounts.lean) · [`Pinned.witnessCounts`](Thomasse/AllDegrees/TwoRoot.lean) |
| Lemma 13. Ruling out the one-path and two-path configurations | [`singleStartImpossible`](Thomasse/AllDegrees/LocalCounts.lean) · [`Pinned.attainable`](Thomasse/AllDegrees/Pinned.lean) · [`Pinned.impossible`](Thomasse/AllDegrees/TwoRoot.lean) |
| Lemma 14. Missing arcs on a cycle interval | [`ReturnData.headsOnCycle`, `intervalRestrictions`](Thomasse/AllDegrees/CycleCuts.lean) |
| Lemma 15. Greedy interval selection on repeated laps | [`countCycleIntervals`, `greedyIntervalBound`](Thomasse/AllDegrees/GreedyIntervals.lean) · [`ReturnData.cycleBalance`](Thomasse/AllDegrees/CycleBalance.lean) · [`sumCycles`](Thomasse/AllDegrees/Main.lean) |

For Lemma 15, the list of marked positions represents the set `S` of predecessors of `Y`. Interval endpoints are inclusive. Lean numbers positions along the repeated cycle and counts the vertices of `A` strictly before a position. The difference of two such counts gives the number of vertices of `A` in the selected interval. The hypothesis is checked on one lap. The proof then selects the earliest remaining end and removes every interval covering it, as in the paper.
