# Mathlib-native statement

`ThomasseMathlib.lean` restates the theorem with Mathlib's `Digraph` on an arbitrary finite vertex type, with out-degree as the `Finset.card` of the out-neighbourhood, and derives it from `Thomasse.AllDegrees.finitePath`. It is a separate Lake package so the main project stays standard-library-only.

```sh
cd mathlib
lake exe cache get
lake build
```

`#print axioms ThomasseMathlib.thomasse` reports `[propext, Classical.choice, Quot.sound]`.
