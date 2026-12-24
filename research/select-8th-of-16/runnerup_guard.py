"""Depth-sensitive projection guard, with explicit surviving comparisons.
Rejecting an opening is not a global lower bound for the 16-element problem."""
import time,collections
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,bits,induced,reduce,static,simple_lower,matching_cost,TABLE
from probe_runnerup import runner
from disk_oracle import Oracle
O=Oracle('corpus.sqlite')
counts=collections.Counter()
@lru_cache(maxsize=50000)
def guard(P,k,budget,M=4):
 P,k=reduce(P,k);n=len(P)
 if simple_lower(P,k)>budget:return True,('static',simple_lower(P,k))
 if n<=12:
  v=O.get(P,k)
  if v is not None:return (v>budget),('oracle',v)
 full=(1<<n)-1;B=below(P)
 for m in range(1,min(M,n-1)+1):
  for rem in combinations(range(n),m):
   mask=sum(1<<x for x in rem);S=full^mask
   for part in range(1<<m):
    D=sum(1<<x for j,x in enumerate(rem) if part>>j&1);U=mask^D
    k2=k-D.bit_count()
    if not 1<=k2<=S.bit_count():continue
    if any(B[x]&~D for x in bits(D)) or any(P[x]&~U for x in bits(U)):continue
    c=sum(not(P[x]&(D|S)) for x in bits(D))+sum(not(B[x]&(S|U)) for x in bits(U))
    Q=induced(P,S);Q2,k3=reduce(Q,k2)
    v=O.get(Q,k2) if len(Q2)<=12 else None
    if v is None:
     cost=matching_cost(Q)
     if cost is None:continue
     v=TABLE[len(Q)][min(k2,len(Q)+1-k2)-1]-cost
    if c+v>budget:return True,('projection',D,U,Q,k2,c,v)
 return False,None

def check(chain=False):
 P,k=reduce(runner(chain),8);n=len(P);B=below(P);unresolved=[];N=0
 print('chain' if chain else 'R16','n',n,'k',k,flush=True)
 t=time.time()
 for x in range(n):
  for y in range(x+1,n):
   if (P[x]|B[x])>>y&1:continue
   N+=1
   X=guard(add(P,x,y),k,12)
   if X[0]:counts[X[1][0]]+=1;continue
   Y=guard(add(P,y,x),k,12)
   if Y[0]:counts[Y[1][0]]+=1;continue
   unresolved.append((x,y))
 print('possible moves',N,'unresolved',len(unresolved),unresolved,'elapsed',round(time.time()-t,2),dict(counts),flush=True)
 return unresolved
if __name__=='__main__':check(False);check(True)
