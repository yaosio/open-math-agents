"""Canonical partial indegree-one shapes on 14 literal vertices.
Missing effect rows are roots of directed outward-tree components.
At most 3 missing rows for a 51-geodesic: 4 distinct one-time variables
give 5 windows with at most 3 variables each, hence <=39 steps.
Two absent signs of a variable is impossible as all 7 must change.
"""
from functional_literal_topologies import graphs,trees,size
from functools import lru_cache
from collections import Counter
import sys
@lru_cache(None)
def forests(n,k):
 if not k:return [()] if n==0 else []
 A=sorted((t for s in range(1,n-k+2) for t in trees(s)),key=lambda t:(size(t),t))
 def rec(rem,kk,i):
  if not kk:
   if not rem:yield ()
   return
  for j in range(i,len(A)):
   t=A[j];s=size(t)
   if s*kk>rem:break
   for R in rec(rem-s,kk-1,j):yield (t,)+R
 return list(rec(n,k,0))
def build(F,G):
 E=[];cycles=[];at=0
 def tree(t,v):
  nonlocal at
  for ch in t:
   w=at;at+=1;E.append((v,w));tree(ch,w)
 for t in F:
  v=at;at+=1;tree(t,v)
 for c in G:
  roots=list(range(at,at+len(c)));at+=len(c);cycles.append(roots)
  for i,v in enumerate(roots):E.append((v,roots[(i+1)%len(c)]))
  for v,t in zip(roots,c):tree(t,v)
 out=Counter(a for a,b in E);par={b:a for a,b in E}
 leaf=[par.get(i,-1)if not out[i]else -1 for i in range(at)]
 return E,cycles,leaf
if __name__=='__main__':
 n=14
 for k in range(1,4):
  A=[build(F,G)for r in range(k,n+1)for F in forests(r,k)for G in graphs(n-r,2)]
  # generate largest cyclic skeletons first; many unanchored instances.
  A.sort(key=lambda x:(sum(p>=0 for p in x[2]),-sum(map(len,x[1])),len(x[1]),x))
  with open(f'functional-partial{k}-n14.txt','w')as f:
   print(n,len(A),file=f)
   for E,C,leaf in A:
    print(len(E),len(C),file=f)
    for p,e in E:print(p,e,file=f)
    for c in C:print(len(c),*c,file=f)
    print(*leaf,file=f)
  print('missing',k,'shapes',len(A),flush=True)
