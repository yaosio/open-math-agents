"""Exact separable-convex relaxation for triple-prefix pair counts.
For fixed heavy prefix geometry and excess, minimize sum C(t,2).
"""
from itertools import product,combinations
from collections import defaultdict
from math import comb
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
reps=[(),((0,0,0),),((0,0,0),(0,1,1)),((0,0,0),(1,1,1)),((0,0,0),(0,1,1),(1,0,1)),((0,0,0),(0,1,1),(0,2,2))]
E=defaultdict(lambda:10**9)
for H in reps:
 h=len(H);U=[p for p in P if all(D(p,q)>=2 for q in H)];O=[p for p in P if p not in H+tuple(U)]
 J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
 for e in product(range(3),repeat=h):
  if h==3 and len(U)==11 and sum(e)>1:continue
  if h==3 and len(U)==12 and sum(e)>2:continue
  heavy=[7+x for x in e];caps=[6]*len(U)+[2-max(e[j] for j in a) for a in J]
  n=100-sum(heavy)
  if n<0 or n>sum(caps):continue
  # Increment cheapest marginal t; all monotone marginal cost sequences.
  vals=[0]*len(caps);cost=sum(comb(x,2) for x in heavy)
  for _ in range(n):
   j=min((j for j in range(len(vals)) if vals[j]<caps[j]),key=lambda j:vals[j]);cost+=vals[j];vals[j]+=1
  E[h,len(U),sum(e)]=min(E[h,len(U),sum(e)],cost)
for k,v in sorted(E.items()):print(*k,v)
for h in range(4):print('base',h,min(v for k,v in E.items() if k[0]==h))
for h in range(1,4):
 print('excess slope',h,min((v-min(z for k,z in E.items() if k[0]==h))//k[2] for k,v in E.items() if k[0]==h and k[2]>0))
