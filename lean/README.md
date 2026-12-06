# Verify Thomassé’s directed path conjecture

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
cd lean
sh verify.sh
```

Elan selects Lean 4.19.0 from `lean-toolchain`. The proof uses the Lean standard library. The script builds the sources with warnings treated as errors, checks the axiom reports, and replays the compiled proof terms through Lean’s kernel. A successful run ends with the number of replayed declarations and confirmation of the theorem and its sharpness.

[Main.lean](Thomasse/AllDegrees/Main.lean) contains three statements. `thomasse` gives a directed path of length at least `2*d`, and `thomasseExact` gives one of length exactly `2*d`. In `finitePath`, the graph is a Boolean adjacency matrix. Its conclusion gives `2*d+1` distinct vertices with an arc between consecutive vertices. [Sharpness.lean](Thomasse/AllDegrees/Sharpness.lean) constructs the extremal cyclic tournaments.

The graph-statement check derives the theorem with separate hypotheses for looplessness and the absence of opposite arcs and with outdegree given by a row sum. It also applies the result to a seven-vertex graph with missing pairs and minimum indegree zero. The verification command checks both declarations. [Graph-statement check](Thomasse/AllDegrees/GraphStatement.lean)

The [audit](Thomasse/AllDegrees/Audit.lean) reports the axiom dependencies. The verifier permits `propext`, `Classical.choice`, and `Quot.sound`. The proof can also be checked with a separate Rust implementation of the type checker. [Independent verification instructions](IndependentCheck.md)
