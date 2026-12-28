#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
CADICAL=${1:-cadical}
mkdir -p replay-output
(cd certificates && sha256sum -c SHA256SUMS)
g++ -O3 -std=c++17 ../source/check_rup.cpp -o replay-output/check_rup
for s in 'xor 0 d' 'plus 0 d' 'xor 0 ccc' 'plus 0 ccc' 'xor 1 d' 'plus 1 d' 'xor 1 noa' 'plus 1 noa' 'xor 1 onea' 'plus 1 onea'; do
  read -r typ cyc branch <<<"$s"; c="$typ$cyc$branch"
  xz -dc "certificates/$c.json.xz" > "replay-output/$c.json"
  python3 source/verify14general.py "$typ" "$cyc" "$branch" "replay-output/$c.json" "replay-output/$c.cnf"
  rc=0; "$CADICAL" --lrat --no-binary "replay-output/$c.cnf" "replay-output/$c.lrat" >"replay-output/$c-solver.log" 2>&1 || rc=$?
  [[ "$rc" = 20 ]]
  replay-output/check_rup "replay-output/$c.cnf" "replay-output/$c.lrat"
done
