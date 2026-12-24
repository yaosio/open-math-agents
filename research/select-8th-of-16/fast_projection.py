"""Enumerate feasible small ideal/upset cuts rather than all deleted subsets
and assignments. Exact oracle lookups, symmetric-openings lower bounds.
"""
import collections,time
from functools import lru_cache
from projection_bound import add,bits,below,induced,reduce,simple_lower,TABLE
from disk_oracle import Oracle
from symmetric_openings import Openings
from probe_runnerup import runner

def ideals(B,maxsize):
 n=len(B);seen={0};layer=[0];res=[(0,)]
 for _ in range(maxsize):
  next=[]
  for D in layer:
   for x in range(n):
    bit=1<<x
    if D&bit or B[x]&~D:continue
    DD=D|bit
    if DD not in seen:seen.add(DD);next.append(DD)
  layer=next
  res.append(tuple(layer))
 return res

def cuts(P,k,M):
 n=len(P);B=below(P);full=(1<<n)-1
 down=ideals(B,min(M,k-1));up=ideals(P,min(M,n-k))
 for size in range(1,M+1):
  for d in range(max(0,size-len(up)+1),min(size,len(down)-1)+1):
   u=size-d
   for D in down[d]:
    for U in up[u]:
     if D&U:continue
     S=full^(D|U);k2=k-d
     c=sum(not(P[x]&~U) for x in bits(D))+sum(not(B[x]&~D) for x in bits(U))
     yield D,U,S,k2,c

O=Oracle('corpus.sqlite')
SYM={n:Openings.load(f'symmetric-{n}.json',n) for n in range(8,17)}
stats=collections.Counter()

@lru_cache(maxsize=100000)
def known(P,k,sym):
 P,k=reduce(P,k);n=len(P)
 if n<=12:
  v=O.get(P,k)
  if v is not None:return v
 if sym and n in SYM:
  v=SYM[n].lookup(P,k)
  if v is not None:return v
 return None

def guard(P,k,budget,M=4,sym=True):
 P,k=reduce(P,k);n=len(P)
 b=simple_lower(P,k)
 if b>budget:return True,('static',b)
 v=known(P,k,sym)
 if v is not None and v>budget:return True,('known',v)
 if n<=12 and v is not None:return False,None
 for D,U,S,k2,c in cuts(P,k,M):
  Q=induced(P,S);v=known(Q,k2,sym)
  if v is None:continue
  if c+v>budget:return True,('projection',D,U,Q,k2,c,v)
 return False,None

def test():
 for chain in (False,True):
  P,k=reduce(runner(chain),8);B=below(P);n=len(P)
  for sym in (False,True):
   survivors=[];t=time.perf_counter()
   for x in range(n):
    for y in range(x+1,n):
     if (P[x]|B[x])>>y&1:continue
     if guard(add(P,x,y),k,12,sym=sym)[0]:continue
     if guard(add(P,y,x),k,12,sym=sym)[0]:continue
     survivors.append((x,y))
   print('chain',chain,'sym',sym,'survivors',len(survivors),survivors,'seconds',round(time.perf_counter()-t,3),flush=True)
if __name__=='__main__':test()
