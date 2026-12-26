"""Search short all-parameter halo paths with globally coherent
colors. Arbitrary halo nodes must have NO sparse-U orientation
for any parameter value, and pass the exact private reservation
audit; their colors are checked against a shared affine orbit
palette. End at canonical U or normalized rich private helper.
Core/promotion overlaps and absolute anchors are separate."""
from exception_canonical_symbolic import *
from canonical_U_symbolic import U_rotations,shift_flags,canon_ok,align,reserve_audit
from affine_orbit_conflict import Palette,gap,may_collide,signature
from symbolic_attach_sorted import source_forall,rich_forall
from itertools import product
from functools import lru_cache
from time import monotonic

@lru_cache(maxsize=100000)
def hub_compatible(S):
 d=len(S[0][2])
 for f in product((0,1),repeat=d):
  for V,g,G in U_rotations(shift_flags(S,f)):
   if good(full(V)) and (g%5 or any(x%5 for x in G)):return False
 return True
def private_rotations(S):
 # Rare-head cut must be last occurrence of the symbol; no
 # predecessor in prefix. Work at last position of its last
 # segment, leaving all growth in prefix, never edited head.
 S=coalesce(S);d=len(S[0][2]);Z=(0,)*d;N=sum(l for a,l,P in S);NN=tuple(sum(P[j]for a,l,P in S)for j in range(d))
 r=0;R=Z
 for i,(a,l,P)in enumerate(S):
  r+=l;R=tuple(x+y for x,y in zip(R,P));cut=r-1
  if any(x==a for x,l,P in S[i+1:])or any(x==(a-1)%5 for x,l,P in S[:i]):continue
  T=[(a,1,Z)]+list(S[i+1:])+[((x+1)%5,l,P)for x,l,P in S[:i]]
  if l>1:T.append(((a+1)%5,l-1,P))
  elif any(P):continue # split positive growth before rare cut
  for q in range(5):
   if (cut+q*N)%5 or any((x+q*y)%5 for x,y in zip(R,NN)):continue
   V=tuple(((x+q)%5,l,P)for x,l,P in T);w,Q=expand_base(V)
   if rich_forall(w,Q)and source_forall(w,Q)and reserve_audit(V)[0]:yield V

def halo_score(S):
 w=full(S);C=Counter(w)
 # Priority to rich-looking free words, then U orientations.
 q=max((sum(min(2,C[(a-j)%5])for a in (0,1,2)) for j in range(5)),default=0)
 return (q,len(C),min(max(C.values()),len(w)-max(C.values())))
def terminal(S):
 w,P=expand_base(S)
 if rich_forall(w,P)and source_forall(w,P)and reserve_audit(S)[0]:return S
 v=next(private_rotations(S),None)
 if v is not None:return v
 # Good U is already a structural endpoint.
 return next((u for u in align(S)if good(full(u))),None)
def search_halo(S,palette,limit=30):
 # State is an oriented halo word; all pumps are residue-split.
 # Search over permitted symbolic neighbors.
 Q=[];parents={};starts={};counter=0
 def consider(V,u,depth):
  nonlocal counter
  if V in parents:return None
  h=terminal(V)
  if h is not None:
   if palette.conflict(V)is not None:return None
   # Endpoint has coherent private/U color; conflict within path
   # still checked in caller, although audit protects private case.
   return V,h
  if not hub_compatible(V):return None
  if not reserve_audit(V)[0]or palette.conflict(V)is not None:return None
  parents[V]=u
  s=halo_score(V)
  heappush(Q,(tuple(-x for x in s),depth,counter,V));counter+=1
  return None
 def finish(V,h,u):
  W=[V]
  if u is not None:
   W.append(u)
   while parents[W[-1]] is not None:W.append(parents[W[-1]])
  W.reverse()
  # Global and intra-path symbolic orbit collision checks.
  local=Palette()
  for z in W:
   if not local.add(z):return None
  for z in W:
   assert palette.add(z)
  return [S]+W+[h]
 for V in edit_neighbors(S):
  r=consider(V,None,1)
  if r:
   H=finish(r[0],r[1],None)
   if H:return H
 if not Q:return None
 seen=0
 while Q and seen<limit:
  _,depth,_,u=heappop(Q);seen+=1
  if depth>=4:continue
  for V in edit_neighbors(u):
   r=consider(V,u,depth+1)
   if r:
    H=finish(r[0],r[1],u)
    if H:return H
 return None
def solve(name,limit):
 B=json.load(open(name+'-canonical-symbolic-unresolved.json'));T={tuple((a,l,tuple(P))for a,l,P in s)for s,why in B if why!='small'}
 T=sorted(T,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))
 C=Counter();A=[];F=[];palette=Palette();st=monotonic()
 # Preserve every already certified canonical-U path, and check
 # every new chosen colored family against that palette.
 old=json.load(open(name+'-canonical-symbolic-attached.json'))
 for H in old:
  for s in H[1::2]:
   V=tuple((a,l,tuple(P))for a,l,P in s);assert palette.add(V),V
 print('seed palette',sum(map(len,palette.index.values())),flush=True)
 for j,S in enumerate(T):
  H=search_halo(S,palette,limit)
  if H is None:F.append(S);C['unresolved']+=1
  else:A.append(H);C['proved']+=1
  if j%25==0:print(name,j,len(T),C,'palette',sum(map(len,palette.index.values())),'sec',round(monotonic()-st,3),flush=True)
 print(name,'halo result',C,'sec',round(monotonic()-st,3),flush=True)
 json.dump(A,open(name+'-symbolic-halo-attached.json','w'),separators=(',',':'));json.dump(F,open(name+'-symbolic-halo-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':solve(sys.argv[1],int(sys.argv[2]))
