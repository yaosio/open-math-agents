#!/usr/bin/env python3
"""Necessary Parseval inequalities for 32 minimal flips in MM y-support affine <=2-flat."""
from itertools import product
H=[[(-1)**((v&y).bit_count()&1) for y in range(4)] for v in range(4)]
P=[]
for d in range(9):
 for c in range(d,11):
  for b in range(c,17):
   a=32-b-c-d
   if a>=b:P.append((a,b,c,d))
print('patterns',len(P)); survivors=[]
for s in P:
 ranges=[list(range(-t,t+1,2)) for t in s]
 best=[-1]*5; nprof=[0]*5
 for h in product(*ranges):
  E=sum(t*t for t in h);W=[sum(h[y]*row[y] for y in range(4)) for row in H]
  if max(map(abs,W))<=4:best[4]=max(best[4],E);nprof[4]+=1
  for y,t in enumerate(s):
   # one sign may be chosen for empty fibers, otherwise h_y is signed s_y
   if abs(h[y])!=t:continue
   for sig in ((1,-1) if t==0 else ((1,) if h[y]>0 else (-1,))):
    if min(sig*H[v][y]*W[v] for v in range(4))>=-4:
     best[y]=max(best[y],E);nprof[y]+=1;break
  if all(b>=0 for b in best) and False:pass
 if min(best)>=0 and sum(best[:4])+60*best[4]>=2048:survivors.append((s,best,sum(best[:4])+60*best[4],nprof))
print('surviving energy patterns',len(survivors));print(*survivors,sep='\n')
