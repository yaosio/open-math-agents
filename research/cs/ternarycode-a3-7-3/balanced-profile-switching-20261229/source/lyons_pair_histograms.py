"""Exact row/column type and cell histograms from attributed Lyons bounds."""
from itertools import combinations_with_replacement
import numpy as np,json,time
R=[q for q in combinations_with_replacement(range(30,38),3) if sum(q)==100];T=set();N=0;t=__import__('time').monotonic()
def rows(r,c):return [(a,b,r-a-b) for a in range(min(18,r+c[0]-48)+1) for b in range(min(18,r+c[1]-48)+1) if 0<=r-a-b<=min(18,r+c[2]-48)]
for i,r in enumerate(R):
 for j,c in enumerate(R):
  if j<i:continue
  A=rows(r[0],c);B=rows(r[1],c)
  for a in A:
   for b in B:
    z=tuple(c[k]-a[k]-b[k] for k in range(3))
    if any(not 0<=z[k]<=min(18,r[2]+c[k]-48) for k in range(3)):continue
    N+=1;T.add((i,j,*sorted(a+b+z)))
assert N==995761
print('tables',N,'distinct typed histograms',len(T),'seconds',time.monotonic()-t)
json.dump(dict(types=R,histograms=sorted(T)),open('/tmp/a373-lyons-pair-histograms.json','w'))
