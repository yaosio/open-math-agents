"""Depth-limited weighted projection verifier.
A retained comparison tree must satisfy depth + answer-partition
penalty <= original budget, by WeightedProjection.lean. Search only
for a refutation; unknown is always returned as not-refuted.
Use published exact ordinary rank oracle to prune. No novel 16 result.
"""
import time,collections
from functools import lru_cache
from itertools import combinations
from projection_bound import bits,below,add,induced,reduce,solved,static
from fast_projection import cuts,known
from rank2 import exact_extreme
from probe_runnerup import runner

class Weighted:
 def __init__(self,P,D,U,S,k):
  self.P=P;self.D=D;self.U=U;self.S=S;self.k=k
  ix=list(bits(S));B=below(P)
  self.Q=induced(P,S)
  self.X=tuple(sum(1<<i for i,x in enumerate(ix) if P[a]>>x&1) for a in bits(D) if not(P[a]&D))
  self.Y=tuple(sum(1<<i for i,x in enumerate(ix) if B[a]>>x&1) for a in bits(U) if not(B[a]&U))
  self.nodes=0
  self.cache={}
  self.pcache={}
 def extrema(self,Q):
  cached=self.pcache.get(Q)
  if cached is not None:return cached
  n=len(Q);B=below(Q);full=(1<<n)-1;lo=100;hi=-1
  for L0 in combinations(range(n),self.k-1):
   L=sum(1<<x for x in L0)
   if any(B[x]&~L for x in L0):continue
   R=full^L
   for e in bits(R):
    if B[e]&R:continue
    A=L|1<<e
    c=sum(not(x&A) for x in self.X)+sum(not(y&R) for y in self.Y)
    lo=min(lo,c);hi=max(hi,c)
  assert 0<=lo<=hi
  ans=(lo,hi);self.pcache[Q]=ans
  return ans
 def refute(self,Q,b,h):
  key=(Q,b,h)
  if key in self.cache:return self.cache[key]
  self.nodes+=1
  result=self._refute(Q,b,h)
  self.cache[key]=result
  return result
 def _refute(self,Q,b,h):
  if b<0:return True
  lb=exact_extreme(Q,self.k)
  if lb is None:lb=known(Q,self.k,True)
  if lb is None:lb=static(Q,self.k)
  least,most=self.extrema(Q)
  if lb+least>b:return True
  if lb+most<=b or h==0:return False
  if solved(Q,self.k):return False # constant partition, caught above
  B=below(Q)
  for x,y in combinations(range(len(Q)),2):
   if (Q[x]|B[x])>>y&1:continue
   if self.refute(add(Q,x,y),b-1,h-1):continue
   if self.refute(add(Q,y,x),b-1,h-1):continue
   return False
  return True

def search(P,k,budget,M=4,horizon=2):
 P,k=reduce(P,k);n=len(P)
 if static(P,k)>budget:return ('static',)
 v=known(P,k,True)
 if v is not None and v>budget:return ('known',)
 tested=nodes=0
 # For a known exact ordinary bound, inspect weighted variants only
 # when the maximal penalty has some chance of making the state hard.
 for D,U,S,k2,c in cuts(P,k,M):
  Q=induced(P,S);v=exact_extreme(Q,k2)
  if v is None:v=known(Q,k2,True)
  if v is None:continue
  if c+v>budget:return ('base',D,U,c,v)
  B=below(P)
  cmax=sum(not(P[x]&D) for x in bits(D))+sum(not(B[y]&U) for y in bits(U))
  if cmax+v<=budget:continue
  W=Weighted(P,D,U,S,k2)
  tested+=1
  if W.refute(Q,budget,horizon):return ('weighted',D,U,k2,c,v,W.extrema(Q),W.nodes,tested)
  nodes+=W.nodes
 return None

if __name__=='__main__':
 import sys
 h=int(sys.argv[1]) if len(sys.argv)>1 else 2
 P,k=reduce(runner(True),8);n=len(P);B=below(P);t=time.time()
 # Probe the chain state directly, then both children of its candidate moves.
 from itertools import combinations
 print('root',search(P,k,13,4,h),time.time()-t,flush=True)
 survivors=[]
 for x,y in combinations(range(n),2):
  if (P[x]|B[x])>>y&1:continue
  a=search(add(P,x,y),k,12,4,h)
  if a is not None:print('reject',x,y,a,round(time.time()-t,3),flush=True);continue
  a=search(add(P,y,x),k,12,4,h)
  if a is not None:print('reject',y,x,a,round(time.time()-t,3),flush=True);continue
  survivors.append((x,y))
  print('survive',x,y,round(time.time()-t,3),flush=True)
 print('survivors',len(survivors),survivors,'seconds',round(time.time()-t,3),flush=True)
