"""Attempt search-free all-order connectivity certificates per finite
sorted-root family. Search small base templates only; check every
parameter assignment using symbolic_pump_multi, not finite samples."""
from sorted_symbolic_bases import *
from rich_entry import rich, hub3, hub4, ordered_hub4
from symbolic_pump_multi import audit
from collections import deque
from functools import lru_cache
from heapq import heappush,heappop
from random import Random

def expand_base(S):
 w=[];P=[];d=len(S[0][2]);zero=(0,)*d
 for a,l,p in S:
  w.extend([a]*l);P.extend([p]+[zero]*(l-1))
 return tuple(w),tuple(P)
def source_forall(w,P):
 # Base then affine normalization. Every pumped position must
 # remain as a tail letter with the same integer lift.
 b=w[0];n=len(w);d=len(P[0])
 if any(P[0])or b in w[1:]or not free(w):return False
 for I in (-1,0):
  L={a%5:a for a in range(I,I+4)}
  if any(a not in L for a in w[1:]):continue
  T=tuple(L[a]for a in w[1:]);A=n-sum(T)
  if not I<=A<=I+3 or A%5==b:continue
  V=(A,)+T
  if I in V and I+3 in V and V.index(I+3)<n-1-V[::-1].index(I):continue
  if free(tuple(x%5 for x in V)):continue
  if any(sum((a-1)*p[j]for a,p in zip(T,P[1:]))for j in range(d)):continue
  return True
 return False

def rich_forall(w,P):
 return rich(w)

def score(w):
 C=Counter(w[1:]);b=w[0];miss=sum(max(0,2-C[a])for a in (0,1,2))
 if b==3:return miss
 return 2*miss+sum(not(C[x] and C[x+1] and w[1:].index(x)<len(w)-2-w[:0:-1].index(x+1))for x in range(3))

def search(S,limit=500):
 w,P=expand_base(S);n=len(w);d=len(P[0]);editable=[i for i in range(1,n)if not any(P[i])]
 if n<8:return None,'small'
 if rich_forall(w,P):return [w],None
 if not source_forall(w,P):return None,'not normalized'
 @lru_cache(None)
 def ok(v):
  if not source_forall(v,P):return False
  return audit([(a,1,p)for a,p in zip(v,P)])[0]
 def neigh(u):
  for i in editable:
   for y in range(5):
    if y==u[i]or y==u[0]:continue
    v=u[:i]+(y,)+u[i+1:]
    if source_forall(v,P):yield v
 # Cheap one-edge certificates first.
 A=[v for v in neigh(w)if rich_forall(v,P)]
 for v in A:
  if ok(v):return [w,v],None
 # Try low-score routes. Do not assume failure means impossibility.
 Q=[];counter=0;heappush(Q,(score(w),0,counter,w));parent={w:None};done=0
 while Q and done<limit:
  sc,depth,_,u=heappop(Q);done+=1
  if depth>=4:continue
  V=sorted(neigh(u),key=score)
  for v in V:
   if v in parent:continue
   if not ok(v):continue
   parent[v]=u
   if rich_forall(v,P):
    H=[v]
    while parent[H[-1]]is not None:H.append(parent[H[-1]])
    return H[::-1],None
   if depth<3:
    counter+=1;heappush(Q,(score(v),depth+1,counter,v))
 return None,'no short path'

def main(limit=20):
 P=json.load(open('sorted-symbolic-bases.json'));S=[tuple((a,l,tuple(B))for a,l,B in s)for s in P]
 st=time.monotonic();C=Counter();out=[];unresolved=[]
 for j,s in enumerate(S):
  H,z=search(s,limit=limit)
  if H is not None:
   C['proved']+=1;out.append((s,H))
  else:C[z]+=1;unresolved.append(s)
  if j%100==0:print('progress',j,C,'sec',round(time.monotonic()-st,3),flush=True)
 print('ALL BASE FAMILIES',len(S),C,'secs',round(time.monotonic()-st,3),flush=True)
 json.dump(out,open('symbolic-sorted-attached.json','w'),separators=(',',':'));json.dump(unresolved,open('symbolic-sorted-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':main(int(sys.argv[1])if len(sys.argv)>1 else 20)
