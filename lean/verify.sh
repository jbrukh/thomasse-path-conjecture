#!/bin/sh
# Build and audit the all-degrees theorem from this standalone project.
set -eu
export LEAN_ABORT_ON_PANIC=1
cd "$(dirname "$0")"

if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--all-degrees" ]; }; then
  echo "Usage: sh verify.sh [--all-degrees]" >&2
  exit 2
fi

if ! command -v lake >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lake" ]; then
    PATH="$HOME/.elan/bin:$PATH"
    export PATH
  else
    echo "Install elan to obtain the pinned Lean toolchain: https://github.com/leanprover/elan" >&2
    exit 1
  fi
fi
lake --version

if grep -rnwE 'sorry|admit|native_decide' Thomasse.lean Thomasse; then
  echo "FAIL: proof placeholder or native evaluation found." >&2
  exit 1
fi
if grep -rnE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]' Thomasse.lean Thomasse; then
  echo "FAIL: axiom declaration found." >&2
  exit 1
fi

lake build
report=$(lake env lean -DwarningAsError=true Thomasse/AllDegrees/Audit.lean)
printf '%s\n' "$report"

for name in thomasse thomasseExact finitePath sharpness GraphStatement.statement onePathBound Pinned.twoPathBound marking ReturnData.markingContradiction; do
  if ! printf '%s\n' "$report" | grep -Fq "'Thomasse.AllDegrees.$name' depends on axioms:"; then
    echo "FAIL: missing axiom report for $name." >&2
    exit 1
  fi
done
allowed='(propext|Classical\.choice|Quot\.sound)'
if printf '%s\n' "$report" | grep 'depends on axioms' | grep -vE "depends on axioms: \[$allowed(, $allowed)*\]\$"; then
  echo "FAIL: unexpected axiom in the audit." >&2
  exit 1
fi

lake env lean -DwarningAsError=true --run ReplayAllDegrees.lean
echo "Verified the exact 2d-arc bound and its sharpness for every positive degree."
