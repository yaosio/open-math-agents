#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p replay-output
(cd certificates && sha256sum -c SHA256SUMS)
g++ -O3 -std=c++17 ../source/check_rup.cpp -o replay-output/check_rup
for c in xor plus; do
  xz -dc "certificates/$c.json.xz" > "replay-output/$c.json"
  xz -dc "certificates/$c.lrat.xz" > "replay-output/$c.lrat"
  python3 source/verify13repair.py "$c" "replay-output/$c.json" "replay-output/$c.cnf"
  replay-output/check_rup "replay-output/$c.cnf" "replay-output/$c.lrat"
done
# The n=12 near-Latin theorem on which this relies is in ../replay.sh.
