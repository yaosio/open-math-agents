"""Replay the chronological exception-route DAG with explicit prior
endpoint inclusion witnesses. If a changed merged palette conflicts,
retain the route as a targeted unresolved obligation rather than claiming
it. Core and the promoted 43304 orbit are always excluded from NEW nodes.
"""
from connected_reuse_search import *
from verify_halo_paths import edit,endpoint
from affine_containment import contains
from pathlib import Path
import os

def verify(n,tag,input_file,seedtag=None,*tags):
 t=monotonic();P=Palette();C=Inclusion();J=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def blocked(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 def add(V):assert P.add(V);C.add(V,True)
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json'):
  if not Path(f).exists():continue
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:add(cv(v))
   if f.startswith('nohead'):J.add(cv(H[0]))
 baseline=os.environ.get('BOX_BASELINE','merged')
 for stem,k,H in json.load(open(f'{baseline}-exception-attached-{n}.json')):
  J.add(cv(H[0]))
  for v in H[2:-1]:add(cv(v))
 assert P.add(PROMO);J.add(PROMO_SOURCE);J.add(PROMO_OWNER)
 for s,p,hit in json.load(open(f'promotion-attached-{n}.json')):
  for v in p[1:-1]:add(cv(v))
 for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:add(cv(v))
 for q in json.load(open('collision-source-exception-residue-private-attached.json')):J.add(cv(q[0]))
 for s,h in json.load(open('collision-source-exception-residue-attached.json')):
  V=cv(h)
  if not blocked(V):J.add(cv(s))
 K=Counter();A=[];U=[];R=[]
 if seedtag and seedtag!='-':
  for p,hit in json.load(open(f'{seedtag}-verified-{n}.json')):
   J.add(cv(p[0]));A.append([p,hit]);K['verified seed']+=1
   for v in p[2:-1]:add(cv(v))
 tags=tags or (tag,)
 L=[x for z in tags for x in json.load(open(f'{z}-attached-{n}.json'))]
 for j,(p,hit) in enumerate(L):
  S,T,*W=map(cv,p);assert same(S,T)and gap(S)==gap(T)==0 and not free(full(S))
  ok=True;local=Palette();st=T
  for V in W[:-1]:
   assert edit(st,V) and not blocked(V),(j,st,V)
   if not exact_audit(V)[0]:
    h=ambiguity(V);assert h and len(h)==2 and gap(h[0])!=gap(h[1]) and all(same(V,x) and source_forall(*expand_base(x))for x in h)
    K['ambiguous edit']+=1
   if P.conflict(V)is not None or not local.add(V):ok=False
   st=V
  E=W[-1];assert same(st,E)and gap(st)==gap(E)and not blocked(E)
  # A private/structural endpoint is self-justifying. Otherwise its
  # exact affine family must lie inside a previously connected family
  # at the same gap. Use the actual available earlier witness.
  actual_hit=C.find(E,True)
  if hit is not None:
   h=cv(hit);assert gap(E)==gap(h)and contains(E,h)
  if actual_hit is not None:K['prior endpoint']+=1
  elif not ((source_forall(*expand_base(E))and exact_audit(E)[0])or endpoint(E)):ok=False;K['endpoint lost']+=1
  if not ok:U.append(S);K['route conflict']+=1;continue
  for v in W[:-1]:add(v)
  J.add(S);A.append([p,actual_hit]);K['verified route']+=1
 for s,h in (x for z in tags for x in json.load(open(f'{z}-source-reuse-{n}.json'))):
  S,H=cv(s),cv(h);assert contains(S,H)
  if J.find(S)is not None:R.append([S,H]);K['source reuse']+=1
  else:U.append(S);K['source reuse lost']+=1
 All={cv(s)for s in json.load(open(input_file))}if os.environ.get('BOX_SPLITMODE')=='broad'else {V for s in json.load(open(input_file))for V in split_short_runs(cv(s))}
 Missing=[s for s in All if not all_core(s)and J.find(s)is None]
 print(n,tag,'REPLAY',K,'coverage',len(All)-len(Missing),'of',len(All),'remaining',len(Missing),'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'{tag}-verified-{n}.json','w'),separators=(',',':'));json.dump(sorted(Missing),open(f'{tag}-real-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':verify(int(sys.argv[1]),sys.argv[2],sys.argv[3],*sys.argv[4:])
