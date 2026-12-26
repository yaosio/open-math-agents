"""Share all exact symbolic routes across the two repeating core variants.
A discovery path was blocked against BOTH variants' possible bridge/core
orbits. Its algebra is unchanged; only the existing palette may differ.
Independently replay in the recipient palette and keep compatible paths.
No new search is needed for a shared path. Rejected paths remain available
for another variant or a later targeted retry.
"""
from verify_exception_halo import *
from affine_containment import Inclusion,contains
from pigeonhole_sources import cover
from exception_rotate_direct import route,rotated_route


def merge(n,donor,prefix="merged"):
 t=monotonic();P=Palette();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=100000)
 def blocked(V):return might_core(V)or any(may_collide(V,T)for T in I[signature(V)[0]])
 fixed=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 J=Inclusion()
 for f in fixed:
  if not Path(f).exists():continue
  for H in json.load(open(f)):
   if f.startswith('nohead'):J.add(cv(H[0]))
   for v in H[1::2]if 'canonical' in f else H[1:-1]:assert P.add(cv(v))
 C=Counter();A=[];U=[];seen=set()
 # Own broad nohead proofs first, then donor broad routes, both pilots,
 # then new collision/nohead refinement. All endpoints connect to
 # independently proven private root/hub, so no dependency on a
 # previous discovered path beyond its color consistency.
 files=[]
 for stem in ('pigeonhole-nohead','ambiguous-halo','nohead-refine','pigeonhole-collision'):
  for k in (n,donor):files.append((stem,k,f'{stem}-attached-{k}.json'))
 for stem,k,f in files:
  if not Path(f).exists():continue
  L=json.load(open(f));cnt=Counter();
  for elem in L:
   p=elem[1]if stem=='ambiguous-halo' else elem
   W0=tuple(cv(s)for s in p)
   if W0 in seen:cnt['identical']+=1;continue
   seen.add(W0)
   s,T,*W=W0;assert same(s,T)and gap(s)==gap(T)==0 and not free(full(s))
   # Existing covered family can be skipped, avoiding redundant colors.
   old=J.find(s)
   if old is not None:cnt['source already covered']+=1;continue
   local=Palette();st=T;ok=True;used=0
   for V in W[:-1]:
    assert edit(st,V),p
    if not exact_audit(V)[0]:
     h=ambiguity(V);assert h is not None and len(h)==2 and gap(h[0])!=gap(h[1]);assert all(same(V,x)and source_forall(*expand_base(x))for x in h);used+=1
    assert not blocked(V)
    if P.conflict(V)is not None or not local.add(V):ok=False
    st=V
   H=W[-1];assert same(st,H)and gap(st)==gap(H)and not blocked(H)
   assert (source_forall(*expand_base(H))and exact_audit(H)[0])or endpoint(H)
   if ok:
    for V in W[:-1]:assert P.add(V)
    J.add(s);A.append([stem,k,p]);cnt['verified']+=1;cnt['ambiguous edges']+=used
   else:U.append([stem,k,s]);cnt['palette conflict']+=1
  C.update(cnt);print(n,f,len(L),cnt,'total seconds',round(monotonic()-t,3),flush=True)
 # Catalogue coverage on broad cones, regardless of origin of proof.
 for kind in ('nohead','collision-source'):
  K=Counter();F=[]
  for s in map(cv,json.load(open(kind+'-symbolic-bases.json'))):
   if all_core(s):K['core']+=1;continue
   r=(route(s)or rotated_route(s))if kind=='collision-source' else None
   if r and not blocked(r[0]):K['direct']+=1;continue
   missing=[]
   for V in cover(s):
    if all_core(V)or J.find(V)is not None:K['cone covered']+=1
    else:missing.append(V);K['cone unresolved']+=1
   if missing:F.extend(missing);K['source unresolved']+=1
   else:K['source covered']+=1
  print(n,kind,'BROAD COVERAGE',K,'sec',round(monotonic()-t,3),flush=True)
  json.dump(F,open(f'{prefix}-{kind}-unresolved-{n}.json','w'),separators=(',',':'))
 print(n,'MERGED PALETTE',C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'{prefix}-exception-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'{prefix}-exception-conflict-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':merge(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
