#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
CXX="${CXX:-g++}"
"$CXX" -O3 -march=native -std=c++17 agent_q5_support_classes_general.cpp -o "$TMP/support"
"$TMP/support" 13 1 >"$TMP/support.log"
python - "$TMP/support.log" >"$TMP/supports.txt" <<'PY'
import re,sys
for l in open(sys.argv[1]):
 m=re.search(r'rep (\d+) orbit \d+ support ([0-9,]+)',l)
 if m:
  T=set(map(int,m[2].strip(',').split(',')));S=sorted(set(range(32))-T)
  print(m[1],*S)
PY
cmp "$TMP/supports.txt" q5-19supports.txt
"$CXX" -O3 -march=native -std=c++17 agent_q5_low_profiles.cpp -o "$TMP/profile"
"$TMP/profile" 19 <"$TMP/supports.txt" >"$TMP/profiles.txt"
cmp "$TMP/profiles.txt" q5-19profiles.txt
"$CXX" -O3 -march=native -std=c++17 agent_q5_profile_orbits.cpp -o "$TMP/orbits"
"$TMP/orbits" 19 <"$TMP/profiles.txt" >"$TMP/reps.txt"
cmp "$TMP/reps.txt" q5-19profile-reps.txt
"$CXX" -O3 -march=native -std=c++17 agent_q5_fourier_max.cpp -o "$TMP/max"
"$CXX" -O3 -march=native -std=c++17 agent_q5_fourier_all.cpp -o "$TMP/all"
for i in $(seq 0 49); do
 "$TMP/max" 19 "$i" <"$TMP/reps.txt" >"$TMP/high-$i.txt"
 cmp "$TMP/high-$i.txt" "agent-q5-fourier19-$i.out"
 if [ -s "$TMP/high-$i.txt" ]; then
  "$TMP/all" 19 "$i" <"$TMP/reps.txt" >"$TMP/all-$i.txt"
  cmp "$TMP/all-$i.txt" "agent-q5-fourier19-all-$i.out"
 fi
done
python agent_q5_fourier_verify_certificates.py
bash agent_q5_19_final_replay.sh
