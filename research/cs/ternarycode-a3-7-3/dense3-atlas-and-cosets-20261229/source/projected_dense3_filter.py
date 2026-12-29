"""Exact table of forbidden 3D slices; return concrete projected subsets.
Only read the independently verified negative table from the complete atlas."""
from itertools import product,combinations
from pathlib import Path
import json,time
F=list(product(range(3),repeat=5))
N=Path('/tmp/a373-projected-dense3-negative.bin').read_bytes()
assert len(N)==1<<24
def bad(m):return bool(N[m>>3]>>(m&7)&1)
S=[]
for cc in combinations(range(5),2):
 other=[j for j in range(5) if j not in cc]
 for v in product(range(3),repeat=2):
  ids=[i for i,w in enumerate(F) if all(w[j]==x for j,x in zip(cc,v))]
  assert len(ids)==27
  S.append(ids)
def match(Q):
 Q=set(Q);out=set()
 for ids in S:
  m=sum(1<<j for j,i in enumerate(ids) if i in Q)
  if not bad(m):continue
  for j in range(27):
   if m>>j&1 and bad(m^(1<<j)):m^=1<<j
  out.add(tuple(ids[j] for j in range(27) if m>>j&1))
 return sorted(out,key=lambda q:(len(q),q))
if __name__=='__main__':
 old=json.load(open('/tmp/a373-global-projected-five-4-benders-manifest.json'))+json.load(open('/tmp/a373-global-projected-five-4-abstract-benders-manifest.json'))
 t=time.monotonic();n=hit=0
 for it,r in enumerate(old):
  q=match(r['selected']);n+=len(q);hit+=bool(q)
  print(it,'matches',len(q),'minimum',len(q[0]) if q else None,flush=True)
 print('total',len(old),'hit',hit,'matches',n,'seconds',time.monotonic()-t)
