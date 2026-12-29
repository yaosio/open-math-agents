#!/bin/sh
# Run at this archive's root. Dependencies: Python+numpy, CaDiCaL 2.1.2, DRAT-trim.
# Supply CADICAL and DRAT_TRIM executable paths if they are not on PATH.
set -eu
CADICAL=${CADICAL:-cadical}
DRAT_TRIM=${DRAT_TRIM:-drat-trim}
python source/verify_large_fibers.py
python source/large_M_fiber.py
for c in 1 2 3 4 5 6; do
  for f in 1 4 7; do
    p="/tmp/a373-largeM-$c-$f-grouped"
    python source/large_M_sat.py "$c" "$f" grouped
    status=0
    "$CADICAL" -q "$p.cnf" "$p.drat" > "$p.out" || status=$?
    test "$status" = 20
    grep '^s UNSATISFIABLE' "$p.out"
    "$DRAT_TRIM" "$p.cnf" "$p.drat" > "$p.verify" 2>&1
    tr '\r' '\n' < "$p.verify" | grep '^s VERIFIED'
    sha256sum "$p.cnf" "$p.drat"
  done
done
