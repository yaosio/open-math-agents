from boundary_private_classify import *
from symbolic_core_catalogue import might_core
from affine_orbit_conflict import may_collide
import symbolic_halo_paths as SH
from collections import Counter,defaultdict
def orientations(S):
 w,P=expand_base(S);d=len(P[0]);N=len(w)
 for i,a in enumerate(w):
  v=w[i:]+tuple((x+1)%5 for x in w[:i]);Q=P[i:]+P[:i]
  for q in range(5):
   h=tuple((x+q)%5 for x in v)
   yield tuple((x,1,p)for x,p in zip(h,Q))
def solve(n,limit):
 B=json.load(open('base-nonstar-uniform.json'));bridges=[tuple((a,l,tuple(P))for a,l,P in T)for pair in B.values()for i,e in pair for T,z in e[-1]if not isstar(tuple(z)) or tuple(z)!=(1,)*5]
 I=defaultdict(list)
 for S in bridges:I[signature(S)[0]].append(S)
 @lru_cache(maxsize=100000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 original_terminal=SH.terminal;original_compatible=SH.hub_compatible
 SH.terminal=lambda S:None if blocked(S)else original_terminal(S)
 SH.hub_compatible=lambda S:not blocked(S)and original_compatible(S)
 P=Palette()
 for file in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json'):
  for H in json.load(open(file)):
   nodes=H[1::2]if 'canonical' in file else H[1:-1]
   for s in nodes:
    V=tuple((a,l,tuple(Q))for a,l,Q in s);assert P.add(V)
 S={tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(f'boundary-unresolved-{n}.json'))}
 C=Counter();A=[];U=[];t=monotonic()
 for j,s in enumerate(sorted(S,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))):
  if blocked(s):C['possibly overlaps bridge']+=1;U.append(s);continue
  found=None;candidates=[]
  # Try sparse U / private-rich oriented endpoints first.
  for V in orientations(s):
   if P.conflict(V)is not None or not SH.hub_compatible(V)or not reserve_audit(V)[0]:continue
   h=SH.terminal(V)
   if h is not None:
    assert P.add(V);found=[s,V,h];break
   candidates.append((halo_score(V),V))
  if found is None:
   for _,V in sorted(set(candidates),reverse=True)[:4]:
    K,_=signature(V)
    if not P.add(V):continue
    H=SH.search_halo(V,P,limit)
    if H is not None:found=[s]+H;break
    P.index[K].pop()
  if found:A.append(found);C['proved']+=1
  else:U.append(s);C['unresolved']+=1
  if j%25==0:print(n,j,len(S),C,'sec',round(monotonic()-t,3),flush=True)
 print(n,'BOUNDARY HALO',C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'boundary-halo-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'boundary-halo-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve(sys.argv[1],int(sys.argv[2]))
