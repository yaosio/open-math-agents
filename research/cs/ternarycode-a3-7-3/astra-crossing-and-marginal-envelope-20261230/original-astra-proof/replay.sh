#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d "$src/run.XXXXXXXX")
echo "Writing intermediate files in $work"
sha256sum -c seeds.sha256
cp axis* seed[0-9]* sq[0-9]* "$work"
cd "$work"
build() { g++ -std=c++20 -march=native -O3 "$src/$1.cpp" -o "$1"; }
mode=${1:-all}
case "$mode" in quick|clean|nine|all) ;; *) echo 'use quick, clean, nine or all' >&2; exit 2;; esac
if [[ $mode == clean || $mode == all ]]; then
  build reduce
  build paired
  python3 "$src/uniform.py"
  test "$(wc -l <Ugood)" = 4844
  ./reduce <Ugood >Utypes
  test "$(wc -l <Utypes)" = 122
  b=0

  ./paired "$b" <Utypes >raw34
  python3 "$src/canonical.py" 34 "$b" <raw34 >types34
  wc -l raw34 types34

    test "$(wc -l <raw34)" = 492
    test "$(wc -l <types34)" = 26
fi
if [[ $mode == quick ]]; then cp "$src/clean34.txt" types34; fi
if [[ -e types34 ]]; then
  build collisions
  head -1 "$src/clean34.txt" | cut -d' ' -f1-16 | ./collisions positive
  ./collisions <types34 | tee align.log
  grep -qx "total 82572 disjoint 0" align.log
fi
if [[ $mode == nine || $mode == all ]]; then
  build empty
  build extend
  build join
  ./empty 1 18 14 >small 2>small.log
  ./empty 0 12 10 >large 2>large.log
  test "$(wc -l <small)" = 26
  test "$(wc -l <large)" = 47
  cat small large | python3 "$src/canonical.py" 36 >types36
  test "$(wc -l <types36)" = 17
  ./extend <types36 | tee ext.log
  test "$(wc -l <ext.log)" = 17
  python3 "$src/squares.py"
  ./join >out
  cmp out "$src/square-results.log"
fi
