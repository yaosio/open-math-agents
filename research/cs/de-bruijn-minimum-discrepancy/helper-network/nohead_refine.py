"""Refine only the few remaining nohead cones, retaining broad paths
and exact inclusion whenever possible. A second pigeonhole cover avoids
small-N fragments; residue splitting is a fallback, not the first step.
"""
from pigeonhole_collision import *
from exception_residue_rotate import residue_split

def refine(n,limit):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 def terminal(S):
  if blocked(S):return None
  h=private_same(S)
  if h is not None:return h
  if exact_audit(S)[0]:return orig_terminal(S)
  return None
 SH.terminal=terminal;SH.hub_compatible=lambda S:not blocked(S)and orig_compatible(S);SH.reserve_audit=permitted
 P=Palette();J=Inclusion()
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:assert P.add(cv(v))
 f=f'exception-halo-verified-{n}.json'
 for kind,H in json.load(open(f)):
  J.add(cv(H[0]))
  for v in H[2:-1]:assert P.add(cv(v))
 # Original canonical/nohead paths are also source coverage.
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json'):
  for H in json.load(open(f)):J.add(cv(H[0]))
 A=[];U=[];R=[];C=Counter();t=monotonic()
 def attempt(V):
  if all_core(V):C['core']+=1;return True
  h=J.find(V)
  if h is not None:R.append([V,h]);C['reuse']+=1;return True
  h=SH.search_halo(V,P,limit)
  if h is None:
   Vs=set(compact_orient(V));Vs.discard(V)
   for T in sorted(Vs,key=halo_score,reverse=True)[:5]:
    h=SH.search_halo(T,P,limit)
    if h:break
  if h:A.append([V]+h);J.add(V);C['path']+=1;return True
  return False
 def save(j):
  for k,L in [('attached',A),('unresolved',U),('reuse',R)]:json.dump(L,open(f'nohead-refine-{k}-{n}.json','w'),separators=(',',':'))
  json.dump({'processed':j,'counts':dict(C)},open(f'nohead-refine-progress-{n}.json','w'))
 S=[cv(s)for s in json.load(open(f'pigeonhole-nohead-unresolved-{n}.json'))]
 for j,s in enumerate(S):
  for V in cover(s):
   if attempt(V):continue
   C['split']+=1
   for W in residue_split(V):
    if not attempt(W):U.append(W);C['unresolved']+=1
  print(n,j,len(S),C,'sec',round(monotonic()-t,3),flush=True);save(j+1)
 print(n,'NOHEAD REFINE',C,'sec',round(monotonic()-t,3),flush=True)
if __name__=='__main__':refine(int(sys.argv[1]),int(sys.argv[2]))
