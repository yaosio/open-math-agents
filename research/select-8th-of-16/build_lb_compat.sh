#!/bin/bash
set -e
R=/workspace/scratch/dafcb3ee3e4b
S="$R/wiki-lean-setup"
export PATH="$S/lean-4.33.1-linux/bin:$PATH"
cd "$S/formal-conjectures"
export LEAN_PATH="$R/cs-select-8th-dec23/lb-compat:$R/cs-select-8th-dec23:$(lake env printenv LEAN_PATH)"
cd "$R/cs-select-8th-dec23"
mkdir -p lb-compat/LB
cp upstream-cremer/code/lean_lb/LB/{Spec,Basic,Count,Closure,World,Local,Tree,Key}.lean lb-compat/LB/
cp upstream-cremer/LICENSE lb-compat/LICENSE
sed -i 's/Mathlib.Basic.Real.Basic/Mathlib.Data.Real.Basic/' lb-compat/LB/Spec.lean
sed -i 's/ite_eq_left/if_pos/g;s/ite_eq_right/if_neg/g' lb-compat/LB/{Local,Tree,Key}.lean
cd lb-compat
for m in Spec Basic Count Closure World Local Tree Key; do
  echo "Building LB.$m"
  lean -j1 -M 3500 -o "LB/$m.olean" "LB/$m.lean"
done
