"""All 35 triple projections balanced implies single counts36-d with
nonnegative deficits sum8, pair table12-d entries d in 0..3. Exact
marginal type envelope for B1,B2 in this special globally forced branch."""
from itertools import product,combinations_with_replacement
from math import comb
from collections import defaultdict
T=[(a,b,8-a-b) for a in range(9) for b in range(a,9) if b<=8-a-b]
R={};tables=0
for i,r in enumerate(T):
 for j,c in enumerate(T):
  if j<i:continue
  rows=[[x for x in product(range(4),repeat=3) if sum(x)==v] for v in r]
  good=[]
  for a in rows[0]:
   for b in rows[1]:
    z=tuple(c[k]-a[k]-b[k] for k in range(3))
    if min(z)<0 or max(z)>3 or sum(z)!=r[2]:continue
    good.append(sum(comb(12-x,2) for x in a+b+z))
  tables+=len(good)
  if good:R[i,j]=R[j,i]=(min(good),max(good))
E=defaultdict(lambda:[10**9,-1]);types=0
for I in combinations_with_replacement(range(len(T)),7):
 pairs=[(I[i],I[j]) for i in range(7) for j in range(i+1,7)]
 if any(p not in R for p in pairs):continue
 B1=sum(sum(comb(36-x,2) for x in T[i]) for i in I)
 l=sum(R[p][0] for p in pairs);h=sum(R[p][1] for p in pairs)
 E[B1][0]=min(E[B1][0],l);E[B1][1]=max(E[B1][1],h);types+=1
print('deficit types',T,'tables',tables,'multisets',types)
for k,(l,h) in sorted(E.items()):print('bound',k,l,h)
