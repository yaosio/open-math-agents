#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p replay-output
g++ -O3 -std=c++17 source/native_compact.cpp -o replay-output/compact
for n in 8 9 10 11 12 13 14; do
  replay-output/compact "$n" > replay-output/compact-n$n.csv
  cmp replay-output/compact-n$n.csv <(xz -dc tables/n$n.csv.xz)
done
python3 source/verify_tables.py replay-output
