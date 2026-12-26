"""Exact C5 f=2 assignment search, 14 incidence shapes, no unrestricted search."""
from agent_c5_incidence import matrices,PAIRS
from itertools import combinations,product
from functools import lru_cache
import json,time
@lru_cache(None)
def choices(a):
 options=[list(combinations(range(5),n))for n in a]
 out=[]
 for Q in product(*options):
  # Canonical representative under common translation of all coordinates.
  i=next(i for i,x in enumerate(Q)if x)
  if Q!=min(tuple(tuple(sorted((x-z)%5 for x in S))for S in Q)for z in Q[i]):continue
  mask=0;good=True
  for j,(u,v)in enumerate(PAIRS):
   T={(y-x)%5 for x in Q[u] for y in Q[v]}
   if len(T)!=len(Q[u])*len(Q[v]):good=False;break
   mask|=sum(1<<(5*j+d) for d in T)
  if not good:continue
  for u,S in enumerate(Q):
   if len(S)==2:
    x,y=S;d=min(y-x,5-y+x);mask|=1<<(50+2*u+d-1)
  out.append((mask,Q))
 return tuple(out)
def solve(A,limit=1000000):
 # independent translations of coordinates in each of the five cycles
 # allow first star's selected coordinates all zero.
 first=tuple((0,)if i else ()for i in A[0]);mask=next(m for m,Q in choices(A[0])if Q==first)
 omit=next(i for i,a in enumerate(A[0])if not a)
 L=[choices(a)for a in A];chosen={0:first};nodes=0;stopped=False
 # If second star covers omitted group, independently translate it
 # to coordinate zero (other groups already fixed).
 if A[1][omit]:L[1]=tuple((m,Q)for m,Q in L[1]if 0 in Q[omit])
 def rec(mask,remain,gauge):
  nonlocal nodes,stopped
  nodes+=1
  if nodes>limit:stopped=True;return None
  if not remain:return [chosen[j]for j in range(6)]
  best=None
  for j in remain:
   opt=[(m,Q)for m,Q in L[j]if not m&mask and (gauge or not A[j][omit]or 0 in Q[omit])]
   if not opt:return None
   if best is None or len(opt)<len(best[1]):best=j,opt
  j,opt=best
  for m,Q in opt:
   chosen[j]=Q;r=rec(mask|m,remain-{j},gauge or bool(A[j][omit]))
   if r:return r
   chosen.pop(j)
   if stopped:return None
  return None
 # We can defer omitted-cycle gauge until first selected ordinary row
 # involving it, or use second star gauge. Thus don't mark it fixed
 # prematurely if row1 hasn't yet been chosen. Row1's extra constraint
 # and any earlier assignment must be consistent: simplest force row1 first.
 for m,Q in L[1]:
  if m&mask:continue
  if A[1][omit] and 0 not in Q[omit]:continue
  chosen[1]=Q;r=rec(mask|m,set(range(2,6)),bool(A[1][omit]))
  if r:return r,nodes,stopped
  if stopped:return None,nodes,stopped
 return None,nodes,stopped

def witness(A,Q):
 B=[tuple(range(5*i,5*i+5))for i in range(2)]
 for j,S in enumerate(Q):
  for z in range(5):
   b=[5*i+(x+z)%5 for i,T in enumerate(S)for x in T]
   if j<2:b.append(25+j)
   B.append(tuple(sorted(b)))
 assert len(B)==32 and all(len(x)==5 for x in B)
 assert all(len(set(a)&set(b))<=1 for a,b in combinations(B,2))
 return B
if __name__=='__main__':
 import sys
 cap=int(sys.argv[1])if len(sys.argv)>1 else 1000000;start=time.monotonic();N=0;U=[]
 for j,A in enumerate(matrices()):
  Q,n,stop=solve(A,cap);N+=n
  print(j,'counts',[len(choices(a))for a in A],'nodes',n,'CAPPED'if stop else 'FOUND'if Q else 'UNSAT',flush=True)
  if Q:
   B=witness(A,Q);print('witness',B,flush=True);json.dump({'matrix':A,'representatives':Q,'blocks':B},open('cwcode27/agent-c5-witness.json','w'));break
  if stop:U.append(j)
 print('total',N,'capped',U,'seconds',time.monotonic()-start)
