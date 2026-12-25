"""Upper bound all shortest paths of one complement-incidence topology.
Every effect has a causal chain to a final literal in its weak bin.
Thus a goal-empty bin receives no moves along a geodesic. Its incident
variables move only away, never back. A no-unconditional nonempty-goal
bin can never be empty (otherwise permanently dead). Count admissible
states grouped by monotone variables; along a path cells form an
inclusion chain. Within each cell use both cardinality and frozen L(r).
"""
from pathlib import Path
from collections import Counter
import itertools,sys
from functools import lru_cache
M=[0,1,3,7,15,29,39,127]
def envelope(B):
 n=sum(map(len,B))//2;nb=len(B);N=1<<n;nbm=(1<<nb)-1
 # bin presence in every orientation
 present=[sum(1<<j for j,bb in enumerate(B)if any((s>>(p//2)&1)==p%2 for p in bb))for s in range(N)]
 result=[]
 # D = bins in which an unconditional action exists.
 for D in range(1<<nb):
  bounds=[]
  for g in range(N):
   E=nbm^present[g]
   must=present[g]&~D
   W=sum(1<<i for i in range(n)if any(E>>j&1 and (2*i in bb or 2*i+1 in bb)for j,bb in enumerate(B)))
   k=W.bit_count();r=n-k
   # Each monotone variable can only flip toward goal. Encode completed bits.
   C=Counter((~(s^g))&W for s in range(N)if present[s]&must==must)
   # Longest possible chain of nonempty cells, ending in all bits complete.
   # A path within each cell uses <= min(C-1, M(r)) moves; crossing contributes 1.
   @lru_cache(None)
   def f(q):
    if not C[q]:return -1000
    w=min(C[q],M[r]+1)
    return w+(max(0,max((f(q^(1<<i))for i in range(n)if q>>i&1),default=0)))
   bounds.append(f(W)-1)
  result.append(bounds)
 return result
def read(path):
 f=open(path);N=int(next(f))
 for t in range(N):
  c,r,k,b=map(int,next(f).split());B=[list(map(int,next(f).split()))[1:]for _ in range(b)]
  yield t,c,B
if __name__=='__main__':
 path=sys.argv[1];out=[]
 for t,c,B in read(path):
  R=envelope(B);out.append(R)
  cut=sum(max(b)<51 for b in R);print(t,'patterns',len(R),'global cut',cut,'goal cut',sum(sum(x<51 for x in b)for b in R),'of',len(R)*128,flush=True)
 with open(path+'.goal-envelope','w')as f:
  print(len(out),file=f)
  for R in out:
   print(len(R),file=f)
   for row in R:print(' '.join(map(str,row)),file=f)
