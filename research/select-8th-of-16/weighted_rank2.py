"""Champion-weighted Floyd lower bound for second-smallest selection.
For each possible smallest key r, let c_r be a guaranteed terminal
penalty under that champion. Then any correct comparison tree has
max(depth + c_champion) >= roots-2+ceil(log2 sum_r 2^(d_r+c_r)).
Floyd potential proof with fixed nonnegative champion weights (ordinary).
Combine with projection rank-partition charges to avoid corpus/search.
"""
from projection_bound import below,bits,induced,reduce,static,add
from fast_projection import cuts
from weighted_guard import Weighted
from probe_runnerup import runner
from itertools import combinations
import time

def weighted_second(Q,X,Y):
 n=len(Q);B=below(Q);full=(1<<n)-1;roots=[r for r in range(n) if not B[r]];weights=[]
 for r in roots:
  L=1<<r;R=full^L
  possible=[e for e in bits(R) if not(B[e]&R)]
  assert possible
  c=min(sum(not(x&(L|1<<e)) for x in X)+sum(not(y&R) for y in Y) for e in possible)
  d=sum(b==L for b in B)
  weights.append((r,d,c))
 return len(roots)-2+(sum(1<<(d+c) for r,d,c in weights)-1).bit_length(),weights

def project_second(P,D,U,S,k2):
 W=Weighted(P,D,U,S,k2)
 if k2==2:return weighted_second(W.Q,W.X,W.Y)
 if k2==len(W.Q)-1:return weighted_second(below(W.Q),W.Y,W.X)
 return None

def rank2_cuts(P,k):
 # Choose all cuts with second rank, or dual second rank. For n<=16
 # and moderate k, this requires deleting at least k-2 low keys.
 from fast_projection import ideals
 n=len(P);full=(1<<n)-1;B=below(P)
 down=ideals(B,k-1);up=ideals(P,n-k)
 for d in range(len(down)):
  for u in range(len(up)):
   nn=n-d-u;k2=k-d
   if nn<2 or k2 not in (2,nn-1):continue
   for D in down[d]:
    for U in up[u]:
     if D&U:continue
     S=full^(D|U)
     yield D,U,S,k2

def best(P,k):
 P,k=reduce(P,k);v=static(P,k);W=None;t=time.time();count=0
 for D,U,S,k2 in rank2_cuts(P,k):
  count+=1;b,w=project_second(P,D,U,S,k2)
  if b>v:v=b;W=(D,U,S,k2,w)
 return v,W,count,time.time()-t

if __name__=='__main__':
 # Example all roots potential with unequal weights.
 print('sample rank2',weighted_second((0,0,0), (1,2), ()))
 for chain in (False,True):
  P,k=reduce(runner(chain),8)
  print('chain',chain,'weighted second projection',best(P,k),flush=True)
