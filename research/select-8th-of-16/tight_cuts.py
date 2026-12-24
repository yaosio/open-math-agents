"""Tight-cut first-comparison exclusions (ordinary proof in TIGHT_CUTS.md).
If known lower V(Q)+charges equals available budget, every comparison
involving deleted keys must itself be eligible to discharge a charge
on the adversarial fixed ordering. If kept, both projected children
must fit the residual budget. This propagates all cuts simultaneously.
"""
import collections,time
from itertools import combinations
from projection_bound import below,bits,induced,reduce,add,static,TABLE
from fast_projection import cuts,known
from probe_runnerup import runner
from rank2 import exact_extreme

def exclusions(P,k,budget,M=4,inside=True):
 P,k=reduce(P,k);n=len(P);B=below(P)
 pairs=set((x,y) for x,y in combinations(range(n),2) if not ((P[x]|B[x])>>y&1))
 reasons={};tight=0
 for D,U,S,k2,c in cuts(P,k,M):
  if TABLE[len(P)-D.bit_count()-U.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<budget:continue
  Q=induced(P,S);v=exact_extreme(Q,k2)
  if v is None:v=known(Q,k2,True)
  if v is None:continue
  if v+c>budget:return pairs|set(reasons),reasons,tight,'lower'
  if v+c!=budget:continue
  tight+=1
  X=sum(1<<i for i in bits(D) if not(P[i]&~U))
  Y=sum(1<<i for i in bits(U) if not(B[i]&~D))
  positions={x:i for i,x in enumerate(bits(S))}
  for a,b in list(pairs):
   z=(1<<a)|(1<<b)
   reason=None
   if z&S==z:
    if inside:
     x,y=positions[a],positions[b]
     for i,j in [(x,y),(y,x)]:
      W=add(Q,i,j);w=exact_extreme(W,k2)
      if w is None:w=known(W,k2,True)
      if w is not None and w>v-1:reason=('kept',D,U,k2,c,v,i,j,w);break
   elif z&D==z:
    if z&X!=z:reason=('lower pair',D,U,k2,c,v,X,Y)
   elif z&U==z:
    if z&Y!=z:reason=('upper pair',D,U,k2,c,v,X,Y)
   elif z&D and z&U:reason=('cross extremes',D,U,k2,c,v,X,Y)
   elif z&D:
    if not z&X:reason=('lower vs kept',D,U,k2,c,v,X,Y)
   elif z&U:
    if not z&Y:reason=('upper vs kept',D,U,k2,c,v,X,Y)
   else:raise AssertionError
   if reason is not None:reasons[(a,b)]=reason;pairs.remove((a,b))
  if not pairs:return set(),reasons,tight,'all moves'
 return pairs,reasons,tight,'unknown'

if __name__=='__main__':
 for chain in (False,True):
  P,k=reduce(runner(chain),8);t=time.time()
  S,R,T,why=exclusions(P,k,13,4)
  print('chain',chain,'tight cuts',T,'forbidden',len(R),'remaining',len(S),why,'kinds',dict(collections.Counter(r[0] for r in R.values())),'seconds',time.time()-t,flush=True)
  print('remain',sorted(S),flush=True)
