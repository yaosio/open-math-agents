#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
CADICAL=${1:-cadical}
MODE=${2:-greedy}
mkdir -p replay-output
(cd certificates && sha256sum -c SHA256SUMS)
g++ -O3 -std=c++17 -shared -fPIC source/local7.cpp -o replay-output/local7.so
g++ -O3 -std=c++17 source/local7bitset.cpp -o replay-output/local7bitset
g++ -O3 -std=c++17 ../source/check_rup.cpp -o replay-output/check_rup
replay-output/local7bitset replay-output/local7-capacity.bin > replay-output/local7hist.txt
python3 source/compare_local.py "$PWD/replay-output/local7.so" replay-output/local7-capacity.bin certificates/local7-profiles.json
python3 source/verify15.py --raw replay-output/local7-capacity.bin --upper certificates/15-dom-merged-profiles.json
if [[ "$MODE" == "fast" ]]; then
  python3 source/verify15.py --zero --raw replay-output/local7-capacity.bin --upper certificates/15-domzero-merged-profiles.json
fi
for t in xor plus; do
 for c in 0 1; do
  opts=()
  if [[ "$MODE" == "fast" && "$c" == 1 ]]; then
    f="15-domzero-${t}10"; upper=15-domzero-merged-profiles.json;opts=(--zero)
  else
    f="15-dom-${t}${c}0"; upper=15-dom-merged-profiles.json
  fi
  xz -dc "certificates/$f.json.xz" >"replay-output/$f.json"
  python3 source/verify15.py "${opts[@]}" --upper "certificates/$upper" --case "$t" --cyc "$c" --bank "replay-output/$f.json" --out "replay-output/$f.cnf"
  rc=0; "$CADICAL" --lrat --no-binary "replay-output/$f.cnf" "replay-output/$f.lrat" >"replay-output/$f-solver.log" 2>&1 || rc=$?
  [[ "$rc" = 20 ]]
  replay-output/check_rup "replay-output/$f.cnf" "replay-output/$f.lrat"
 done
done
