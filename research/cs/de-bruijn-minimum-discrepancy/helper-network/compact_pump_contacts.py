"""Try affine pump redistribution within the same constant-symbol run.
Only fixed positions near the run endpoints and one representative per
mod-five interior offset are needed for the pilot. Successful witnesses
are exact; a missing witness is not a universal nonexistence result.
No parameter is enumerated and no entire de Bruijn word is materialized.
"""
from force_to_private import *
from canonical_U import free
from itertools import product
from symbolic_core_catalogue import all_core
from affine_containment import cv
from exception_canonical_symbolic import coalesce

def offsets(l):return sorted({0,l-1,*range(1,min(l-1,6)),*range(max(1,l-6),l-1)})
def allocate(P,left,right):
 Z=(0,)*len(P)
 if not left and not right:
  if not any(P):yield Z,Z
 elif not left:yield Z,P
 elif not right:yield P,Z
 else:
  J=[j for j,p in enumerate(P)if p]
  for f in product((0,1),repeat=len(J)):
   A=tuple(p if i in J and f[J.index(i)] else 0 for i,p in enumerate(P));yield A,tuple(p-a for p,a in zip(P,A))
def parts(a,l,P,k,edit=False):
 m=l-k-int(edit)
 for A,B in allocate(P,k,m):
  L=((a,k,A),)if k else ();R=((a,m,B),)if m else ()
  yield L,R

def compact_orient(S):
 S=coalesce(S);N=sum(l for a,l,P in S);d=len(S[0][2]);NN=tuple(sum(P[j]for a,l,P in S)for j in range(d));r=0;R=(0,)*d
 for i,(a,l,P)in enumerate(S):
  for k in offsets(l):
   for L,V in parts(a,l,P,k):
    A=L[0][2]if L else (0,)*d;C=tuple(x+y for x,y in zip(R,A))
    for q in range(5):
     if (r+k+q*N)%5 or any((x+q*y)%5 for x,y in zip(C,NN)):continue
     yield coalesce(tuple(((x+q)%5,m,Q)for x,m,Q in V+S[i+1:])+tuple(((x+q+1)%5,m,Q)for x,m,Q in S[:i]+L))
  r+=l;R=tuple(x+y for x,y in zip(R,P))
def compact_edit(S):
 S=coalesce(S);Z=(0,)*len(S[0][2])
 for i,(a,l,P)in enumerate(S):
  for k in offsets(l):
   for L,R in parts(a,l,P,k,edit=True):
    for b in range(5):
     if b==a:continue
     V=coalesce(S[:i]+L+((b,1,Z),)+R+S[i+1:]);
     if not free(tuple(x for x,l,P in V)):continue
     yield V

def solve(f,cap):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=100000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 A=[];U=[];C=Counter();t=time.monotonic();S={cv(s)for s in json.load(open(f))};S=sorted(S,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s));S=[s for s in S if s[0][2]]
 for j,s in enumerate(S[:cap]):
  found=None;seen=set()
  for T in compact_orient(s):
   if T in seen:continue
   seen.add(T)
   for V in compact_edit(T):
    H=private_same(V)
    if H is not None and not blocked(V):found=[s,T,V,H];break
   if found:break
  if found:A.append(found);C['proved']+=1
  else:U.append(s);C['unresolved']+=1
  if j%25==0:print(j,C,'sec',round(time.monotonic()-t,3),flush=True)
 print('COMPACT PUMP',C,'sec',round(time.monotonic()-t,3),flush=True)
 json.dump(A,open('compact-pump-attached.json','w'),separators=(',',':'));json.dump(U,open('compact-pump-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':solve(sys.argv[1],int(sys.argv[2]))
