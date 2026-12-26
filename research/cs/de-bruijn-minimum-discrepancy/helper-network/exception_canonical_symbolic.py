"""Construct all-parameter canonical-U paths from normalized
forced source families. Each edge is one fixed-coordinate
edit; each reorientation preserves gap on all parameters.
Search caps are discovery-only; failure leaves an obligation."""
from canonical_U_symbolic import *
from canonical_U import free,score
from weak_hub_test import good
from near_symbolic_bases import canonseg
from exception_residue_rotate import residue_split
from heapq import heappush,heappop
from time import monotonic
from collections import Counter
import json,sys

def coalesce(S):
 out=[]
 for a,l,P in S:
  if not l and not any(P):continue
  if out and out[-1][0]==a:
   x,c,Q=out.pop();out.append((a,c+l,tuple(u+v for u,v in zip(P,Q))))
  else:out.append((a,l,P))
 return tuple(out)
def edit_neighbors(S):
 w,P=expand_base(S);d=len(P[0]);Z=(0,)*d;n=len(w)
 for i,x in enumerate(w):
  if any(P[i]):
   # Move the pump to an adjacent identical letter, preserving
   # the original family before the coordinate edit.
   j=next((j for j in(i-1,i+1)if 0<=j<n and w[j]==x),None)
   if j is None:continue
   Q=list(P);Q[j]=tuple(a+b for a,b in zip(P[i],P[j]));Q[i]=Z
  else:Q=P
  for y in range(5):
   if y==x:continue
   v=w[:i]+(y,)+w[i+1:]
   if not free(v):continue
   yield tuple((a,1,B)for a,B in zip(v,Q))
def aligned_neighbors(S):
 for V in edit_neighbors(S):
  for H in align(V):yield V,H
def search(S,limit=40):
 w,P=expand_base(S)
 if len(w)<9:return None,'small'
 # priority search over certified phase+gap states.
 Q=[];counter=0;parent={};start={}
 for V,H in aligned_neighbors(S):
  if H in parent:continue
  if good(full(H)):return [S,V,H],None
  parent[H]=None;start[H]=V
  s=score(full(H));heappush(Q,(tuple(-x for x in s),1,counter,H));counter+=1
 if not Q:return None,'no entry'
 seen=0
 while Q and seen<limit:
  _,depth,_,u=heappop(Q);seen+=1
  if depth>=5:continue
  for V,H in aligned_neighbors(u):
   if H in parent:continue
   parent[H]=(u,V)
   if good(full(H)):
    path=[H]
    while parent[path[-1]] is not None:
     prev,mid=parent[path[-1]];path.extend((mid,prev))
    path.extend((start[path[-1]],S));return path[::-1],None
   if depth<4:
    s=score(full(H));heappush(Q,(tuple(-x for x in s),depth+1,counter,H));counter+=1
 return None,'no path'
def split_min(S,minimum=9):
 n=sum(l for a,l,P in S);d=len(S[0][2])
 if n>=minimum or not d:yield S;return
 j=max(range(d),key=lambda i:sum(P[i]for a,l,P in S))
 Z=tuple((a,l,P[:j]+P[j+1:])for a,l,P in S)
 T=tuple((a,l+P[j],P)for a,l,P in S)
 yield from split_min(Z,minimum);yield from split_min(T,minimum)
def solve(name,limit,minimum):
 st=monotonic();C=Counter();A=[];B=[]
 S=[tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(name+'-symbolic-bases.json'))]
 from exception_rotate_direct import route,rotated_route
 for j,s in enumerate(S):
  if name!='nohead' and (r:=route(s)or rotated_route(s)):
   C['direct unsplit']+=1;continue
  for T in residue_split(s):
   for V in split_min(T,minimum):
    r,why=search(V,limit)
    if r is None:B.append((V,why));C[why]+=1
    else:A.append(r);C['proved']+=1
  if j%5==0:print(name,j,C,'sec',round(monotonic()-st,3),flush=True)
 print(name,'complete',C,'sec',round(monotonic()-st,3),flush=True)
 json.dump(A,open(name+'-canonical-symbolic-attached.json','w'),separators=(',',':'))
 json.dump(B,open(name+'-canonical-symbolic-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':solve(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
