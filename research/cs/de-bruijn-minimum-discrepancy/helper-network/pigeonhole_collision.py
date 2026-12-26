"""Use the small overlapping-cone cover for collision sources; prefer
universal paths over residue-specific enumeration. Incremental checkpoint
preserves every discovered witness. Existing verified palettes must remain
compatible; source inclusion is an exact sufficient shortcut.
"""
from pigeonhole_sources import *
from affine_containment import Inclusion

def run_collision(n,limit):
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
 if Path(f).exists():
  for kind,H in json.load(open(f)):
   J.add(cv(H[0]))
   for v in H[2:-1]:assert P.add(cv(v))
 else:
  for H in json.load(open(f'pigeonhole-nohead-attached-{n}.json')):
   J.add(cv(H[0]))
   for v in H[2:-1]:assert P.add(cv(v))
 S=[cv(s)for s in json.load(open('collision-source-symbolic-bases.json'))];C=Counter();A=[];U=[];R=[];t=monotonic()
 # Prefer small templates first; they often cover others by inclusion.
 S=sorted(S,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))
 def save(j):
  for k,L in [('attached',A),('unresolved',U),('reuse',R)]:json.dump(L,open(f'pigeonhole-collision-{k}-{n}.json','w'),separators=(',',':'))
  json.dump({'processed':j,'total':len(S),'counts':{str(k):v for k,v in C.items()}},open(f'pigeonhole-collision-progress-{n}.json','w'))
 for j,s in enumerate(S):
  if all_core(s):C['core']+=1;continue
  r=route(s)or rotated_route(s)
  if r and not blocked(r[0]):C['prior direct']+=1;continue
  L=list(cover(s));F=[]
  for V in L:
   if all_core(V):C['cone core']+=1;continue
   existing=J.find(V)
   if existing is not None:R.append([V,existing]);C['cone reuse']+=1;continue
   h=SH.search_halo(V,P,limit)
   if h is None:
    Vs=set(compact_orient(V));Vs.discard(V)
    for T in sorted(Vs,key=halo_score,reverse=True)[:4]:
     h=SH.search_halo(T,P,limit)
     if h:break
   if h:A.append([V]+h);J.add(V);C['cone path']+=1
   else:F.append(V);C['cone unresolved']+=1
  if F:U.extend(F);C['source unresolved']+=1
  else:C['source covered']+=1
  if j%25==0:print(n,j,len(S),C,'sec',round(monotonic()-t,3),flush=True);save(j+1)
 print(n,'COLLISION PIGEONHOLE',C,'sec',round(monotonic()-t,3),flush=True);save(len(S))
if __name__=='__main__':run_collision(int(sys.argv[1]),int(sys.argv[2]))
