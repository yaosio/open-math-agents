"""Safe aggregate occupancy envelope for one triple projection.
Exact heavy geometry and capacities; relax all other tail compatibility.
"""
from itertools import product,combinations
from collections import defaultdict
from math import comb
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
E=defaultdict(lambda:[10**9,-1,0]);scenarios=set()
for h in range(4):
 for H in combinations(P,h):
  if any(D(a,b)<2 for a,b in combinations(H,2)):continue
  U=[p for p in P if all(D(p,q)>=2 for q in H)]
  if h==3 and len(U)<10:continue
  O=[p for p in P if p not in H+tuple(U)]
  J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
  for e in product(range(3),repeat=h):
   cap=tuple(sorted([2-max(e[j] for j in a) for a in J],reverse=True))
   if 7*h+sum(e)+6*len(U)+sum(cap)<100:continue
   scenarios.add((h,len(U),tuple(sorted(e)),cap))
# Enumerate relaxed size-six counts and nonheavy occupation.
for h,u,e,cap in scenarios:
 heavy=[7+x for x in e];rem=100-sum(heavy)
 for k in range(min(u,12-h)+1):
  # k exact size-six uncovered cells, others capacity <=5.
  fixed=heavy+[6]*k
  caps=sorted([5]*(u-k)+list(cap),reverse=True)
  n=100-sum(fixed)
  if n<0 or n>sum(caps):continue
  # Convex max by greedily filling largest cap, min by smallest current t.
  rest=n;mx=sum(comb(x,2) for x in fixed)
  for c in caps:
   x=min(c,rest);mx+=comb(x,2);rest-=x
  assert rest==0
  a=[0]*len(caps);mn=sum(comb(x,2) for x in fixed)
  for _ in range(n):
   j=min((j for j in range(len(a)) if a[j]<caps[j]),key=lambda j:a[j]);mn+=a[j];a[j]+=1
  v=E[h,u,h+k];v[0]=min(v[0],mn);v[1]=max(v[1],mx);v[2]+=1
for (h,u,n6),(lo,hi,n) in sorted(E.items()):print(h,u,n6,lo,hi,n)
for h in range(4):print('heavy',h,'B3-proj max',max(v[1] for k,v in E.items() if k[0]==h),'min',min(v[0] for k,v in E.items() if k[0]==h))
