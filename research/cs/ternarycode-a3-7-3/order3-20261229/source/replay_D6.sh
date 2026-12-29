#!/bin/sh
# Reconstruct the 168 verified cases (170 certificates: 239,7 split by d2=4,5,6).
set -eu
CADICAL=${CADICAL:-cadical}; DRAT_TRIM=${DRAT_TRIM:-drat-trim}
python source/six_fiber_profiles.py
while read -r c f mode cnf_hash proof_hash; do
  [ "$c" = representative ] && continue
  base="/tmp/a373-largeM-$c-$f-$mode"
  python source/large_M_sat.py "$c" "$f" "$mode"
  printf '%s  %s\n' "$cnf_hash" "$base.cnf" | sha256sum -c -
  status=0
  "$CADICAL" -q "$base.cnf" "$base.drat" > "$base.out" || status=$?
  test "$status" = 20
  "$DRAT_TRIM" "$base.cnf" "$base.drat" > "$base.verify" 2>&1
  tr '\r' '\n' < "$base.verify" | grep '^s VERIFIED'
done < logs/D6-verified-manifest.tsv
