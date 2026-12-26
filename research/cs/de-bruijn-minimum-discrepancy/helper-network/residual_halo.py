"""Retry residual boundary/root obligations with conditional starts.
A boundary start overlapping a reserved core/bridge is already connected
there; its new path is only used off that overlap. All later vertices
remain strictly blocked from core/nonuniform bridges. For a private root,
try alternative twisted phases with the same invariant star gap.
"""
from root_halo import *
from affine_orbit_conflict import gap
from compact_pump_contacts import compact_orient

def run(n,limit,kind):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list);active=[cv(T)for i,e in B[str(n)]for T,z in e[-1]if tuple(z)!=(1,)*5]
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 SH.terminal=lambda S:None if blocked(S)else orig_terminal(S)
 SH.hub_compatible=lambda S:not blocked(S)and orig_compatible(S)
 P=Palette()
 for file in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json')+((f'boundary-halo-retry-attached-{n}.json',) if kind=='root' else ()):
  for H in json.load(open(file)):
   nodes=H[1::2]if 'canonical' in file else H[1:-1]
   for s in nodes:assert P.add(cv(s))
 # Store chosen start (separate from original) in both outputs.
 S={cv(s)for s in json.load(open(f'{kind}-halo-unresolved-{n}.json'))};A=[];U=[];C=Counter();t=monotonic()
 for j,S in enumerate(sorted(S,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))):
  if all_core(S)or any(match_template(S,T)for T in active):C['covered bridge/core']+=1;continue
  found=None;candidates=[]
  # Boundary start is free and can choose any gap. A private root
  # start must keep its originally prescribed gap.
  Vset={coalesce(V)for V in orientations(S) if kind=='boundary' or gap(V)==gap(S)}
  for V in sorted(Vset,key=halo_score,reverse=True):
   if P.conflict(V)is not None or not orig_compatible(V)or not reserve_audit(V)[0]:continue
   # Start may itself be blocked on a subfamily; those parameter
   # values are already covered, so only later vertices must avoid it.
   h=orig_terminal(V)
   if h is not None:
    assert P.add(V);found=[S,V,h];break
   candidates.append(V)
  if found is None:
   for V in candidates[:10]:
    K,_=signature(V);assert P.add(V)
    H=SH.search_halo(V,P,limit)
    if H is not None:found=[S]+H;break
    P.index[K].pop()
  if found:A.append(found);C['proved']+=1
  else:U.append(S);C['unresolved']+=1
  if j%5==0:print(n,kind,j,len(S),C,'sec',round(monotonic()-t,3),flush=True)
 print(n,kind,'RESIDUAL',C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'{kind}-halo-retry-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'{kind}-halo-retry-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
