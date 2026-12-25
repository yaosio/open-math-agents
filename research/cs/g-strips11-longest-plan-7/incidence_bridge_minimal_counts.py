from complement_incidence_topologies import connected_topologies,bins,connected,total
from complement_incidence_refined_count import refined_bound
from functools import lru_cache
from collections import Counter
from math import prod
import sys
def bridges(E):
 def reach(s,j):
  W={s}
  while True:
   Q=W|{v for i,(u,v) in enumerate(E)if i!=j and u in W}|{u for i,(u,v) in enumerate(E)if i!=j and v in W}
   if W==Q:return W
   W=Q
 return {i for i,(u,v) in enumerate(E)if u!=v and v not in reach(u,i)}
@lru_cache(None)
def raw(B,W):
 return prod(2+sum(p//2!=e//2 for p in B) if W>>(e//2)&1 else prod(1+k for k in Counter(p//2 for p in B if p//2!=e//2).values())+1 for e in B)
@lru_cache(None)
def conn(B,W):
 if len(B)<=1:return raw(B,W)
 ans=raw(B,W)
 for q in range(1,(1<<len(B))-1,2):
  X=tuple(e for i,e in enumerate(B)if q>>i&1);Y=tuple(e for i,e in enumerate(B)if not(q>>i&1))
  ans-=conn(X,W)*raw(Y,W)
 return ans
if __name__=='__main__':
 rank=int(sys.argv[1]);A=connected_topologies(7);R=[]
 for E,aut in A.items():
  if 7-len(set(x for e in E for x in e))+1!=rank or refined_bound(E)<51:continue
  J=bridges(E)
  if not J:continue
  W=sum(1<<i for i in J);B=bins(E);C=prod(conn(tuple(b),W)for b in B);orig=prod(connected(tuple(b))for b in B)
  R.append((C,orig,W,E))
 R.sort()
 print('rank',rank,'types',len(R),'bridge-minimal raw',sum(x[0]for x in R),'original raw',sum(x[1]for x in R))
 for x in R[:20]+R[-5:]:print(x)
 with open(f'incidence-rank{rank}-bridged-minimal.txt','w') as f:
  print(len(R),file=f)
  for C,orig,W,E in R:
   B=bins(E);print(C,orig,W,len(B),file=f)
   for b in B:print(len(b),*b,file=f)
