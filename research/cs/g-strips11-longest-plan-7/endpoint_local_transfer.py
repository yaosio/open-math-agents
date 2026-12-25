"""Transfer exact saturated-family exclusions by endpoint-region guard
equivalence. For target template B' and endpoint pair (s,t), all descendant
s->t paths lie in V=R_B'[s] intersect Pred_B'[t]. If every row guard on B'
restricted to transitions within V can be expressed as an OR of common
guards from a certified base B intersect B', then any descendant induces
the same path graph on V as some subgraph of B and B'. Hence no long path.
"""
from pathlib import Path
from collections import Counter,defaultdict
import sys,json
import row_family_saturation as r
def rows(f):
 R=[set()for _ in range(14)]
 for l in Path(f).read_text().splitlines():
  p,e=map(int,l.split());R[e].add(p)
 return R
def local_mask(V,e):
 m=0;u=V&r.OLD[e]
 while u:
  b=u&-u;x=b.bit_length()-1;u^=b
  if V>>(x^(1<<(e//2)))&1:m|=b
 return m
def covered(V,B,C):
 for e in range(14):
  m=local_mask(V,e)
  old=[r.T[p]&m for p in B[e]&C[e]]
  for p in B[e]-C[e]:
   target=r.T[p]&m;z=0
   for a in old:
    if not a&~target:z|=a
   if z!=target:return False
 return True
def main(template,bases):
 B=rows(template);R=r.reach(r.read(template));P=[sum(1<<s for s in range(128)if R[s]>>t&1)for t in range(128)]
 reps=json.loads(Path(template.replace('.rules','-pair-orbits.json')).read_text())
 C=[rows(f)for f in bases];regions=defaultdict(list)
 for s,t,m in reps:regions[R[s]&P[t]].append((s,t,m))
 total=coveredn=coveredpairs=0;remain=[];by=Counter()
 for V,T in regions.items():
  a=next((i for i,b in enumerate(C)if covered(V,B,b)),None)
  if a is not None:coveredn+=len(T);coveredpairs+=sum(m for s,t,m in T);by[bases[a]]+=len(T)
  else:remain.extend(T)
 total=sum(m for s,t,m in reps)
 print(template,'regions',len(regions),'candidate orbits',len(reps),'transferred',coveredn,'pairs',coveredpairs,'of',total,'remaining',len(remain),'starts',len(set(s for s,t,m in remain)),'via',dict(by))
 Path(template.replace('.rules','-untested-pair-orbits.json')).write_text(json.dumps(remain))
if __name__=='__main__':main(sys.argv[1],sys.argv[2:])
