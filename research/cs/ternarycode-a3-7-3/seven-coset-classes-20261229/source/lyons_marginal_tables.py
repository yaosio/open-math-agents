"""Exact 3x3 occupancy tables under Lyons's reported global cuts.
Completeness of N(2,5,3)<=52 was reviewed and partially replayed, not fully
independently replayed by us; any deduction using that bound is attributed."""
from itertools import combinations_with_replacement,product
from collections import Counter
import json,time
R=[q for q in combinations_with_replacement(range(30,38),3) if sum(q)==100]
print('row types',R,'min/max sumsq',min(sum(x*x for x in r) for r in R),max(sum(x*x for x in r) for r in R))
out=[];start=time.monotonic();alltables=0;globalmax=0;globalmin=10000
def rows(r,c):
 return [(a,b,r-a-b) for a in range(min(18,r+c[0]-48)+1) for b in range(min(18,r+c[1]-48)+1) if 0<=r-a-b<=min(18,r+c[2]-48)]
for i,r in enumerate(R):
 for j,c in enumerate(R):
  if j<i:continue
  A=rows(r[0],c);B=rows(r[1],c);L=[]
  for a in A:
   for b in B:
    z=tuple(c[k]-a[k]-b[k] for k in range(3))
    if any(not 0<=z[k]<=min(18,r[2]+c[k]-48) for k in range(3)):continue
    val=sum(x*x for q in [a,b,z] for x in q);L.append(val)
  rec=dict(i=i,j=j,count=len(L),min=min(L) if L else None,max=max(L) if L else None)
  out.append(rec);alltables+=len(L)
  if L:globalmax=max(globalmax,max(L));globalmin=min(globalmin,min(L))
 print(i,r,'done',time.monotonic()-start,flush=True)
print('sorted marginal pair table count',alltables,'min/max sumsq',globalmin,globalmax,'incompatible marginal pairs',[(x['i'],x['j']) for x in out if not x['count']])
json.dump(dict(types=R,pairs=out,min=globalmin,max=globalmax),open('/tmp/a373-lyons-marginal-tables.json','w'))
