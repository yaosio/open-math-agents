#!/bin/sh
set -eu
# Run within a Lean 4.33.1 Mathlib project, passing the absolute source directory.
s="$1"
export LEAN_PATH="$s:${LEAN_PATH:-}"
for module in Incidence Triples LineGeometry OrderedLine FourSubsets IndexAP Doubles Formula AxisCount DoubleLink SumArithmetic Count4 SignedMain GeneratingFunction; do
  lean --root="$s" -o "$s/$module.olean" "$s/$module.lean"
done
python3 "$s/check_formula.py"
