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

| Paper | Lean sources |
|---|---|
| §2, Lemmas 2–4. Moving the endpoint and counting extra heads | [Endpoint families](Thomasse/AllDegrees/Endpoints.lean) · [Counting arcs](Thomasse/AllDegrees/Rows.lean) |
| §§3–4, Lemmas 5–9. Choosing cycles and forcing a return to the fixed prefix | [Threshold](Thomasse/AllDegrees/Extremal.lean) · [Reserved support](Thomasse/AllDegrees/Support.lean) · [Fixed prefix](Thomasse/AllDegrees/Prefix.lean) · [Return](Thomasse/AllDegrees/Return.lean) |
| §§5–6, Lemmas 10–13. The two entrances and the two-path obstruction | [Starting sets](Thomasse/AllDegrees/Starts.lean) · [Common root](Thomasse/AllDegrees/CommonRoot.lean) · [Two roots](Thomasse/AllDegrees/TwoRoot.lean) |
| §7, Lemmas 14–15. Missing arcs on intervals and the final count | [Interval counts](Thomasse/AllDegrees/Intervals.lean) · [Repeated laps](Thomasse/AllDegrees/Laps.lean) · [Cycle inequality](Thomasse/AllDegrees/CycleBalance.lean) · [Conclusion](Thomasse/AllDegrees/Main.lean) |

In §7 the paper selects disjoint intervals over several laps of a cycle. The Lean proof derives the same per-cycle inequality by tracking the cumulative count of positions in the set `A` across laps.
