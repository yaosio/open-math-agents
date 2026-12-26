"""Independent guards for all recorded collision contacts, source endpoints and hub compatibility."""
from final_collision_repair import *
from verify_halo_paths import edit,endpoint
from pathlib import Path
from collections import Counter
from itertools import product
import time
def audit(n):
 P=Palette();C=Inclusion();J=Inclusion();counts=Counter();errors=[]
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 @lru_cache(None)
 def check(S):return SH.hub_compatible(S)
 @lru_cache(None)
 def priv(S):return source_forall(*expand_base(S)) and not any(S[0][2]) and S[0][1]==1 and exact_audit(S)[0]
 def add(V,tag):
  if not check(V):errors.append(('hub',tag,V))
  if not P.add(V):errors.append(('palette',tag,V))
  C.add(V,True)
 def record(S,T,W,tag,initial=None):
  if initial is None:initial=[]
  if not free(full(S)) and gap(S)==0:pass
  else:errors.append(('not forced',tag,S))
  if not same(S,T) or gap(S)!=gap(T):errors.append(('initial phase',tag,S,T))
  st=T
  for V in W[:-1]:
   if not edit(st,V) or not permitted(V)[0] or block(V): errors.append(('edit/permit/block',tag,st,V))
   st=V
  E=W[-1]
  if not same(st,E) or gap(st)!=gap(E):errors.append(('final phase',tag,st,E))
  if C.find(E,True) is None and not priv(E) and not endpoint(E):errors.append(('endpoint',tag,E))
  for V in initial+W[:-1]:add(V,tag)
  J.add(S);counts[tag[0]]+=1
 def phase_record(p,tag):
  S,T,V,R,W,E=map(cv,p[:6])
  if not (same(S,T)and gap(S)==gap(T)==0 and not free(full(S)) and edit(T,V) and same(V,R) and gap(V)==gap(R) and ((same(R,W)and gap(R)==gap(W)) or edit(R,W)) and same(W,E) and gap(W)==gap(E)):errors.append(('phase edge',tag,S,T,V,R,W,E))
  for X in (V,W):
   if not permitted(X)[0] or block(X):errors.append(('phase permit/block',tag,X))
  if C.find(E,True) is None and not priv(E) and not endpoint(E):errors.append(('phase end',tag,E))
  for X in (V,W):add(X,tag)
  J.add(S);counts[tag[0]]+=1
 # Fixed seed paths are independently checked in earlier specific verifiers.
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for j,p in enumerate(json.load(open(f))):
   if f.startswith('nohead'):J.add(cv(p[0]))
   for v in p[1::2]if 'canonical' in f else p[1:-1]:add(cv(v),(f,j))
 baseline='merged-repaired'
 for j,(stem,k,p) in enumerate(json.load(open(f'{baseline}-exception-attached-{n}.json'))):
  S,T,*W=map(cv,p)
  record(S,T,W,('merged',j))
 kept=cv(json.load(open(f'special-kept-private-{n}.json')))
 assert priv(kept);add(kept,('kept',0))
 add(PROMO,('promo',0));J.add(PROMO_SOURCE);J.add(PROMO_OWNER)
 for j,(s,p,hit) in enumerate(json.load(open(f'promotion-attached-{n}.json'))):
  for v in p[1:-1]:add(cv(v),('promotion',j))
 for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:add(cv(v),('promotion universal',0))
 if n==7:
  for j,(p,hit) in enumerate(json.load(open('nohead-final-verified-7.json'))):
   S,T,*W=map(cv,p)
   record(S,T,W,('nohead-final',j))
  for tag in ('tail-pair','tail-pair-retry'):
   for j,(s,h,v,p,hit) in enumerate(json.load(open(f'{tag}-attached-7.json'))):
    S,H,V=map(cv,(s,h,v));T,*W=map(cv,p);assert edit(S,H)and edit(H,V)and same(V,T)and gap(V)==gap(T)
    # T is helper instead of initial forced source; verify path after prefix separately.
    st=T
    for X in W[:-1]:
     if not edit(st,X) or not permitted(X)[0] or block(X):errors.append(('tail edit/permit/block',tag,j,X))
     st=X
    E=W[-1]
    if not same(st,E) or gap(st)!=gap(E) or (C.find(E,True) is None and not priv(E) and not endpoint(E)):errors.append(('tail endpoint',tag,j,E))
    for X in [H,V]+W[:-1]:add(X,(tag,j))
    J.add(S)
   for s,h in json.load(open(f'{tag}-promotion-reuse-7.json')):assert contains(cv(s),PROMO_SOURCE);J.add(cv(s))
  for j,p in enumerate(json.load(open('nohead-other-globally-verified-7.json'))):
   S,T,*W=map(cv,p)
   record(S,T,W,('nohead-other',j))
 else:
  for j,(p,hit) in enumerate(json.load(open('broad-conflict-verified-5.json'))):
   S,T,*W=map(cv,p);record(S,T,W,('broad-conflict',j))
  for j,(kind,p) in enumerate(json.load(open('nohead-donor-verified-5.json'))):
   if kind=='regular':S,T,*W=map(cv,p);record(S,T,W,('donor regular',j))
   elif kind=='tail':
    s,h,v,W,hit=p;J.add(cv(s));[add(cv(x),('donor tail',j))for x in [h,v]+W[1:-1]]
   elif kind=='explicit':J.add(cv(p[0]));[add(cv(x),('donor explicit',j))for x in p[1:]]
 for j,q in enumerate(json.load(open('collision-source-exception-residue-private-attached.json'))):
  S,T,V,E=map(cv,q)
  if not block(V):
   if not (same(S,T) and gap(S)==gap(T)==0 and edit(T,V) and same(V,E) and gap(V)==gap(E) and priv(E) and check(V)):errors.append(('direct private',j,q))
   J.add(S)
 for j,(s,h) in enumerate(json.load(open('collision-source-exception-residue-attached.json'))):
  S,H=cv(s),cv(h)
  if not block(H):
   r=route(S)or rotated_route(S)
   if r is None or r[0]!=H:errors.append(('direct route',j,S,H))
   if not priv(H) and not (good(full(H)) and check(H)):errors.append(('direct endpoint',j,S,H))
   J.add(S)
 for j,(tag,p,hit) in enumerate(json.load(open(f'global-collision-verified-{n}.json'))):
  S,T,*W=map(cv,p);record(S,T,W,('global-collision',j))
 for j,(kind,tag,p,hit) in enumerate(json.load(open(f'final-candidates-verified-{n}.json'))):
  if kind=='phase':phase_record(p,('final phase',j))
  elif kind=='route':S,T,*W=map(cv,p);record(S,T,W,('final route',j))
  elif kind=='bridge':
   S,T,V,W,E=map(cv,p)
   if not (same(S,T)and gap(S)==gap(T)==gap(W)==0 and edit(T,V)and edit(V,W)and permitted(V)[0]and not block(V)and not block(W)and not free(full(W)) and J.find(W)):errors.append(('bridge',j,p))
   add(V,('bridge',j));J.add(S)
 print(n,counts,'errors',len(errors),flush=True)
 json.dump(errors,open(f'agent-mixed-audit-errors-{n}.json','w'))
for n in (7,5):audit(n)
