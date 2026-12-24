"""Only test known monotone permanent-clear failures, not enlarge scan."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from collections import Counter
import time,json
a=SourceFileLoader("a","revisit-permanent-clear.py").load_module()
b=SourceFileLoader("b","revisit-reversible-protection.py").load_module()
cases=[]
for fn in ['revisit-range.jsonl']:
    for line in Path(fn).read_text().splitlines():
        r=json.loads(line);n=r['n']
        if n>10000:continue
        P=tuple(p for p,_ in a.fac(n))
        if not any(any(Z%p and W%p==0 for p in P) for _,_,_,Z,W in r.get('path',[])):continue
        q=a.find(n,0)
        if q['status'].startswith('no '):cases.append(n)
c=Counter()
for n in sorted(set(cases)):
    r=b.test(n,5);c[r['status']]+=1
    if r['status']!='witness':print(json.dumps(r),flush=True)
print(json.dumps(dict(cases=len(set(cases)),counts=dict(c))),flush=True)
