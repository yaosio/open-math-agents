"""Reduce normalized exceptional forced sources to the already
isolated private-helper subsystem. An endpoint need not be rich:
its sorting theorem brings it to a root. Only accept all-parameter
source equality and exact reservation consistency, gap-preserving
reorientation, and a fixed-coordinate contact from the uniform source.
"""
from forced_reuse import *
from symbolic_attach_sorted import source_forall,rich_forall
from symbolic_pump_multi import audit
from boundary_private_classify import private_any
from symbolic_halo_paths import private_rotations
from symbolic_core_catalogue import might_core
from affine_orbit_conflict import may_collide
from functools import lru_cache
from collections import defaultdict
from canonical_U_symbolic import full
@lru_cache(maxsize=120000)
def private_same(S):
 S=coalesce(S);d=len(S[0][2]);Z=(0,)*d;N=sum(l for a,l,P in S);NN=tuple(sum(P[j]for a,l,P in S)for j in range(d));r=0;R=Z
 for i,(a,l,P)in enumerate(S):
  r+=l;R=tuple(x+y for x,y in zip(R,P));cut=r-1
  if any(x==a for x,l,P in S[i+1:])or any(x==(a-1)%5 for x,l,P in S[:i]):continue
  T=[(a,1,Z)]+list(S[i+1:])+[((x+1)%5,l,P)for x,l,P in S[:i]]
  if l>1:T.append(((a+1)%5,l-1,P))
  elif any(P):continue
  for q in range(5):
   if (cut+q*N)%5 or any((x+q*y)%5 for x,y in zip(R,NN)):continue
   V=tuple(((x+q)%5,l,P)for x,l,P in T);w,Q=expand_base(V)
   if source_forall(w,Q)and audit(V)[0]:return V
 return None

def solve(f):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     S=cv(T);I[signature(S)[0]].append(S)
 @lru_cache(maxsize=100000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 S={cv(s)for s in json.load(open(f))};A=[];U=[];C=Counter();start=time.monotonic()
 for j,S in enumerate(sorted(S,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))):
  if all_core(S):C['core']+=1;continue
  found=None;seen=set()
  for T in sources(S):
   if T in seen:continue
   seen.add(T)
   for V in edit_neighbors(T):
    H=private_same(V)
    if H is not None and not blocked(V):found=[S,T,V,H];break
   if found:break
  if found:A.append(found);C['private']+=1
  else:U.append(S);C['unresolved']+=1
  if j%100==0:print(j,C,'sec',round(time.monotonic()-start,3),flush=True)
 print('FORCE TO PRIVATE',C,'sec',round(time.monotonic()-start,3),flush=True)
 json.dump(A,open(f.replace('unresolved','private-attached'),'w'),separators=(',',':'));json.dump(U,open(f.replace('unresolved','private-unresolved'),'w'),separators=(',',':'))
if __name__=='__main__':solve(sys.argv[1])
