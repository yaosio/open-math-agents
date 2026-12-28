#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
CADICAL=${1:-cadical}
mkdir -p replay-output
g++ -O3 -std=c++17 source/check_rup.cpp -o replay-output/check_rup
for c in tt cyc no4; do
  xz -dc certificates/n11-$c.json.xz > replay-output/n11-$c.json
  python3 source/verify_templates.py 11 "$c" factor11 replay-output/n11-$c.json replay-output/$c.cnf
done
for c in ttt ttc; do
  xz -dc certificates/n12-$c.json.xz > replay-output/n12-$c.json
  python3 source/verify_templates.py 12 "$c" latin12 replay-output/n12-$c.json replay-output/12-latin-$c.cnf
done
for c in source mixed; do
  xz -dc certificates/n12-$c.json.xz > replay-output/n12-$c.json
  python3 source/verify_nopart.py "$c" replay-output/n12-$c.json replay-output/fresh-$c.cnf
done
for c in tt cyc no4 12-latin-ttt 12-latin-ttc fresh-source fresh-mixed; do
  rc=0; "$CADICAL" --lrat --no-binary replay-output/$c.cnf replay-output/$c.lrat > replay-output/$c-solver.log 2>&1 || rc=$?
  [[ "$rc" = 20 ]]
  replay-output/check_rup replay-output/$c.cnf replay-output/$c.lrat
 done
