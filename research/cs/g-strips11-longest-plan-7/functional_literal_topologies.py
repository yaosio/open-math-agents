"""Canonical loopless indegree-one literal dependency graph shapes.
Each component has a directed cycle of length>=2 with unlabeled rooted
out-trees attached; cyclic sequences modulo rotation, then multiset of
components. Optional strong-graph necessary condition: no source 2-cycle
can be in a >=51 full strong task (must contain complementary pair, which
makes that variable independently controllable).
"""
from functools import lru_cache
from collections import Counter
import time,sys
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def trees(n):
 if n==1:return [()]
 # canonical child multiset, sorted by size then shape
 alltrees=[t for k in range(1,n)for t in trees(k)]
 alltrees.sort(key=lambda t:(size(t),t))
 def rec(rem,i):
  if rem==0:yield ();return
  for j in range(i,len(alltrees)):
   x=alltrees[j];k=size(x)
   if k>rem:break
   for y in rec(rem-k,j):yield (x,)+y
 return list(rec(n-1,0))
@lru_cache(None)
def comp_size(c):return sum(map(size,c))
@lru_cache(None)
def components(n,mincycle=2):
 ans=[]
 def rec(rem,k):
  if rem==0:
   if k>=mincycle:yield ()
   return
  for s in range(1,rem+1):
   for t in trees(s):
    for rest in rec(rem-s,k+1):yield (t,)+rest
 # avoid generating enormous single tree when need>=2 cycle nodes
 for s in range(1,n-mincycle+2):
  for t in trees(s):
   for tail in rec(n-s,1):
    c=(t,)+tail
    if len(c)>=mincycle and c==min(c[i:]+c[:i]for i in range(len(c))):ans.append(c)
 return sorted(ans)
@lru_cache(None)
def graphs(n,mincycle=2):
 allc=[c for k in range(mincycle,n+1)for c in components(k,mincycle)]
 allc.sort(key=lambda c:(comp_size(c),c))
 def rec(rem,i):
  if not rem:yield ();return
  for j in range(i,len(allc)):
   c=allc[j];k=comp_size(c)
   if k>rem:break
   for R in rec(rem-k,j):yield (c,)+R
 return list(rec(n,0))
if __name__=='__main__':
 t=time.monotonic()
 for N in range(2,15):
  A=graphs(N,2);B=graphs(N,3)
  print(N,'rooted trees',len(trees(N)),'components',len(components(N,2)),'graphs',len(A),'no 2cycles',len(B),'time',time.monotonic()-t,flush=True)
 print('component number distribution no2',Counter(len(x)for x in B))
