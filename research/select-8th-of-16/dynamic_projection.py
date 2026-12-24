"""Input-dependent mandatory comparison count, strengthened uniform bound.
For cut D<S<U, one must compare each lower deleted key x having no
known successor at or below the answer with a larger key <= answer.
Dual upper keys. Counts disjoint, every comparison is skipped.
Minimize over compatible rank partitions on retained S.
"""
from itertools import combinations
from projection_bound import below,bits,induced,reduce,add,static
from fast_projection import cuts,known
from rank2 import exact_extreme
from probe_runnerup import runner
import collections,time

def min_savings(P,D,U,S,k,base=0):
 B=below(P);Xd=[x for x in bits(D) if not(P[x]&D)];Yu=[y for y in bits(U) if not(B[y]&U)]
 # Each compatible partition of the retained keys admits a linear extension.
 minc=len(Xd)+len(Yu);s=tuple(bits(S))
 for lows in combinations(s,k-1):
  L=sum(1<<x for x in lows)
  if any(B[x]&S&~L for x in lows):continue
  R=S^L
  for e in bits(R):
   if B[e]&R:continue
   a=L|1<<e; b=R
   c=sum(not(P[x]&a) for x in Xd)+sum(not(B[y]&b) for y in Yu)
   if c<minc:minc=c
   if minc==base:return minc
 return minc

def improved(P,k,budget,M=4):
 P,k=reduce(P,k);n=len(P)
 v=static(P,k)
 if v>budget:return True,('static',v)
 v=known(P,k,True)
 if v is not None and v>budget:return True,('known',v)
 if n<=12 and v is not None:return False,None
 for D,U,S,k2,c in cuts(P,k,M):
  Q=induced(P,S);v=exact_extreme(Q,k2)
  if v is None:v=known(Q,k2,True)
  if v is None:continue
  if c+v>budget:return True,('base',D,U,Q,k2,c,v)
  # Maximal D/minimal U are the only keys that could be charged.
  B=below(P)
  cmax=sum(not(P[x]&D) for x in bits(D))+sum(not(B[y]&U) for y in bits(U))
  if cmax+v<=budget:continue
  cc=min_savings(P,D,U,S,k2,c)
  if cc+v>budget:return True,('dynamic',D,U,Q,k2,c,cc,v)
 return False,None

if __name__=='__main__':
 for chain in (False,True):
  P,k=reduce(runner(chain),8);n=len(P);B=below(P);t=time.time();count=collections.Counter();surv=[]
  for x,y in combinations(range(n),2):
   if (P[x]|B[x])>>y&1:continue
   a=improved(add(P,x,y),k,12)
   if a[0]:
    count[a[1][0]]+=1
    if a[1][0]=='dynamic':print('new witness',x,y,a[1],flush=True)
    continue
   b=improved(add(P,y,x),k,12)
   if b[0]:
    count[b[1][0]]+=1
    if b[1][0]=='dynamic':print('new witness',y,x,b[1],flush=True)
    continue
   surv.append((x,y))
  print('chain',chain,'counts',dict(count),'survivors',len(surv),surv,'elapsed',time.time()-t,flush=True)
