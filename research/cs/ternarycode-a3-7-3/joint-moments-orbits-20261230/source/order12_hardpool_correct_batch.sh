#!/bin/bash
set -u
for k in "$@"; do
 f=../scratch-cache/order12-hardpool$k
 python order12_hardpool_sat_correct.py "$k" || { echo "$k BUILD ERROR"; continue; }
 /tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical -t 90 "$f-correct.cnf" "$f-correct.drat" >"$f-correct.satlog"
 r=$?; echo "pool $k status $r"
 if [ "$r" = 10 ]; then python - "$k" <<'PY'
from pathlib import Path
import sys,itertools
k=sys.argv[1];p=Path('../scratch-cache');W=list(map(int,(p/f'order12-hardpool{k}.txt').read_text().split()))[1:];core=list(map(int,(p/f'order12-hardcore{k}.txt').read_text().split()))
v=[int(x) for l in (p/f'order12-hardpool{k}-correct.satlog').read_text().splitlines() if l.startswith('v ') for x in l[2:].split()]
C=core+[W[i-1] for i in v if 1<=i<=len(W)];assert len(set(C))==len(C)==100
S=[''.join(str(w//3**i%3) for i in range(6,-1,-1)) for w in C];assert all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(S,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(S)+'\n');print('VERIFIED 100')
PY
 break
 elif [ "$r" = 20 ]; then
  /tmp/drat-trim/drat-trim "$f-correct.cnf" "$f-correct.drat" -t 120 >"$f-correct.verify"
  grep -q 's VERIFIED' "$f-correct.verify" || echo "$k PROOF FAILED"
 fi
done
