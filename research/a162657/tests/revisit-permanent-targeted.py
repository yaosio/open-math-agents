"""Falsify permanent-clear hypothesis only on prior two-prime witnesses
that actually restored a cleared target, rather than sweep numbers."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import json,collections
s=SourceFileLoader('s','lts-2300-dec23/revisit-permanent-clear.py').load_module()
cases=set()
for f in ['revisit-range.jsonl','revisit-range2.jsonl']:
 for line in (Path('lts-2300-dec23')/f).read_text().splitlines():
  r=json.loads(line);n=r['n'];P=[p for p,e in s.fac(n)]
  if len(P)!=2:continue
  if any(any(Z%p and W%p==0 for p in P) for a,e,d,Z,W in r['path']):cases.add(n)
cnt=collections.Counter();maxstates=0;maxn=0
for n in sorted(cases):
 r=s.find(n,3);cnt[r['status']]+=1
 if r['status']!='witness':print(json.dumps(r),flush=True)
 if r['states']>maxstates:maxstates=r['states'];maxn=n
print(json.dumps(dict(cases=len(cases),counts=cnt,maxstates=maxstates,maxn=maxn)),flush=True)
