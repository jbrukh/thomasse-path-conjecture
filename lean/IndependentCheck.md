# Independent type check of the all-degrees theorem

Nanoda, a separate type checker written in Rust, checked the exported proof of the theorem and its sharpness example. The export included the exact-length statement, the finite Boolean adjacency-matrix and row-sum formulations, and the cyclic tournament's regularity and explicit spanning path. Nanoda checked 3,197 declarations, including their standard-library dependencies. It accepted only `propext`, `Classical.choice` and `Quot.sound`. [Nanoda source at the verified revision](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) · [Lean declaration exporter at the verified revision](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d)

To reproduce the independent check, start in the `lean/` directory of this repository. These commands use Git, elan and Cargo.

```sh
work=$(mktemp -d)
git clone --quiet --depth 1 --branch v4.19.0 https://github.com/leanprover/lean4export.git "$work/lean4export"
git -C "$work/lean4export" checkout --quiet bae5a4a9c1cddec1fd97a82907cb5be9da884b2d
git clone --quiet https://github.com/ammkrn/nanoda_lib.git "$work/nanoda"
git -C "$work/nanoda" checkout --quiet 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$work/lean4export" && lake build Export)
cargo build --release --locked --manifest-path "$work/nanoda/Cargo.toml"

lake build
LEAN_PATH="$PWD/.lake/build/lib/lean:$work/lean4export/.lake/build/lib/lean" \
  lean --run "$work/lean4export/Main.lean" -- Thomasse.AllDegrees.Sharpness Thomasse.AllDegrees.GraphStatement -- \
    Thomasse.AllDegrees.thomasse Thomasse.AllDegrees.thomasseExact \
    Thomasse.AllDegrees.finitePath Thomasse.AllDegrees.GraphStatement.statement \
    Thomasse.AllDegrees.sharpness Thomasse.AllDegrees.cyclicTournament Thomasse.AllDegrees.cyclicRow \
    Thomasse.AllDegrees.cyclicSpanningPath > "$work/proof.ndjson"
"$work/nanoda/target/release/nanoda_bin" nanoda.json < "$work/proof.ndjson"
```

The checker prints the finite-matrix and sharpness statements and finishes with `Checked 3197 declarations with no errors`. In the finite-matrix statement, `p` assigns distinct vertices to positions zero through `2*d`. For each of the first `2*d` positions, the matrix entry for the arc to the next vertex is true.
