#!/bin/bash
# Exact local profile result; not a proof of the full order-16 conjecture.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"; mkdir -p tt3/results
g++ -O3 -march=native -std=c++20 "$here/source/local8directclean.cpp" -o direct
g++ -O3 -march=native "$here/source/local8bitset.cpp" -o bitset
g++ -O3 -march=native "$here/source/profile16count.cpp" -o count
for p in {0..7}; do
 ./bitset "$p" > "tt3/results/local8bitset-$p.txt"
done
pids=()
for p in {0..7}; do
 (./direct "$p" > "tt3/results/direct-$p.txt"
  cmp "tt3/results/direct-$p.txt" "tt3/results/local8bitset-$p.txt"
  cmp "tt3/results/local8-direct-$p.bin" "tt3/results/local8-bitset-$p.bin") &
 pids+=("$!")
 if ((p%4==3)); then
  # Wait on each job, not only the last status.
  for j in "${pids[@]}"; do wait "$j"; done
  pids=()
 fi
done
for j in "${pids[@]}"; do wait "$j"; done
  pids=()
sha256sum tt3/results/local8-bitset-*.bin
for p in {0..7}; do
 for k in 19 20; do
  OPENBLAS_NUM_THREADS=1 python "$here/source/profile16split.py" "$p" "$k" 600
  ./count "$p" "$k" | tee -a tt3/results/profile16-independent.log
 done
done
python "$here/source/verify16.py"
