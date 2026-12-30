"""Independent Python replay of endpoint covariance exclusions.
Fixed edge order, independent min completion table; no SAT."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
J=list(combinations(range(7),2));I={e:i for i,e in enumerate(J)};T=list(combinations(range(7),3))
def charge(diag,es):
 n=len(diag);return sum((2*(sum(diag)+2*sum(v*s[i]*s[j] for (i,j),v in zip(combinations(range(n),2),es))))%3 for z in product((1,2),repeat=n-1) for s in [(1,*z)])
@lru_cache(None)
def lb(d,x):
 return min(charge((d,0,0),a) for a in product(*[(0,1,2) if u==3 else (u,) for u in x]))
def run(counts,F):
 d=[v for v,n in enumerate(counts) for _ in range(n)];edges=[tuple(I[j] for j in combinations(t,2)) for t in T];diag=[sum(d[j] for j in t)%3 for t in T]
 q=[3]*21;init=sum(lb(z,(3,3,3)) for z in diag);nodes=0;surv=0
 def dfs(i,v):
  nonlocal nodes,surv
  nodes+=1
  if v>F[1]:return
  if i==21:
   for k in range(2,8):
    cost=sum(charge(tuple(d[j] for j in s),tuple(q[I[e]] for e in combinations(s,2))) for s in combinations(range(7),k))
    if cost>F[k-2] or (F[k-2]-cost)%3:return
   surv+=1;return
  inc=[j for j,t in enumerate(edges) if i in t]
  old=sum(lb(diag[j],tuple(q[a] for a in edges[j])) for j in inc)
  for z in range(3):
   q[i]=z;new=sum(lb(diag[j],tuple(q[a] for a in edges[j])) for j in inc)
   dfs(i+1,v-old+new);q[i]=3
 dfs(0,init);assert surv==0
 print('verified',counts,F,'nodes',nodes)
import sys
for l in Path('../scratch-cache/endpoint-variance-cases-1140-43.txt').read_text().splitlines():
 a=list(map(int,l.split()))
 if a[0]==int(sys.argv[1]):run(a[5:8],a[8:])
