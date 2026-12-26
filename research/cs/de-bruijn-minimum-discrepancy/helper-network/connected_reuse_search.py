"""Domino reuse: a new exceptional path may terminate at an affine
subfamily of ANY already connected coloured halo orbit, not only a
private/helper hub. Exact parameterwise inclusion + identical gap
makes the previous connectivity proof applicable without another search.
This stage consumes the independently merged recipient palette, then
maintains an acyclic sequence of newly proved routes.
"""
from merge_exception_palettes import *
from affine_containment import Inclusion
from compact_pump_contacts import compact_orient
PROMO=((0,1,(0,)),(1,13,(1,)),(2,1,(0,)),(4,1,(0,)),(1,1,(0,)))
PROMO_SOURCE=((0,1,(0,)),(1,13,(1,)),(2,1,(0,)),(1,2,(0,)))
PROMO_OWNER=((2,1,(0,)),(0,2,(0,)),(1,13,(1,)),(2,1,(0,)))


def split_short_runs(S,minimum=17):
 # An affine run of base length one cannot donate a fixed edit
 # position if its pump carrier is that only coordinate. Split
 # only the variables that can make that run non-singleton.
 for a,l,P in S:
  if l>=2 or not any(P):continue
  j=next(i for i,p in enumerate(P)if p)
  Z=tuple((a,l,P[:j]+P[j+1:])for a,l,P in S)
  V=tuple((a,l+P[j],P)for a,l,P in S)
  yield from split_short_runs(Z,minimum);yield from split_short_runs(V,minimum);return
 yield from (v for v in split_min(S,minimum) if sum(l for a,l,P in v)>=minimum)

def run(n,input_file,limit,cap,tag="connected-reuse",seedtag=None,baseline="merged",splitmode="short"):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def blocked(S):return might_core(S)or (Path(f"promotion-universal-path-{n}.json").exists()and may_collide(S,PROMO))or any(may_collide(S,T)for T in I[signature(S)[0]])
 P=Palette();C=Inclusion();J=Inclusion()
 def add(V):assert P.add(V);C.add(V,True)
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json'):
  if not Path(f).exists():continue
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:add(cv(v))
   if f.startswith('nohead'):J.add(cv(H[0]))
 for stem,k,H in json.load(open(f'{baseline}-exception-attached-{n}.json')):
  J.add(cv(H[0]))
  for v in H[2:-1]:add(cv(v))
 if Path(f'promotion-universal-path-{n}.json').exists():
  assert P.add(PROMO);J.add(PROMO_SOURCE);J.add(PROMO_OWNER)
  for s,p,hit in json.load(open(f'promotion-attached-{n}.json')):
   for v in p[1:-1]:add(cv(v))
  for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:add(cv(v))
 # These prior routes durably prove source coverage without an arbitrary
 # color assignment; direct routes touching the promoted orbit are
 # excluded and the special owner is separately covered.
 for q in json.load(open('collision-source-exception-residue-private-attached.json')):J.add(cv(q[0]))
 for s,h in json.load(open('collision-source-exception-residue-attached.json')):
  V=cv(h)
  if not blocked(V):J.add(cv(s))
 if seedtag and seedtag!="-":
  # Only independently replayed prefix paths are permitted seeds.
  for p,hit in json.load(open(f'{seedtag}-verified-{n}.json')):
   J.add(cv(p[0]))
   for v in p[2:-1]:add(cv(v))
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 def terminal(S):
  if blocked(S):return None
  h=private_same(S)
  if h is not None:return h
  if exact_audit(S)[0]:
   h=orig_terminal(S)
   if h is not None:return h
  if C.find(S,True)is not None:return S
  return None
 SH.terminal=terminal;SH.hub_compatible=lambda S:not blocked(S)and orig_compatible(S);SH.reserve_audit=permitted
 A=[];U=[];R=[];K=Counter();t=monotonic();S={cv(s)for s in json.load(open(input_file))}if splitmode=="broad" else {V for s in json.load(open(input_file))for V in split_short_runs(cv(s))}
 L=sorted(S,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))[:cap]
 def save(j):
  json.dump(A,open(f'{tag}-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'{tag}-unresolved-{n}.json','w'),separators=(',',':'));json.dump(R,open(f'{tag}-source-reuse-{n}.json','w'),separators=(',',':'));json.dump({'processed':j,'total':len(L),'counts':dict(K)},open(f'{tag}-progress-{n}.json','w'))
 for j,s in enumerate(L):
  if all_core(s):K['core']+=1;continue
  old=J.find(s)
  if old is not None:K['source reuse']+=1;R.append([s,old]);continue
  found=None
  for V in [s]+sorted(set(compact_orient(s))-{s},key=halo_score,reverse=True)[:(100 if splitmode=="wide" else 6)]:
   H=SH.search_halo(V,P,limit)
   if H:found=[s]+H;break
  if found:
   end=found[-1];hit=C.find(end,True);A.append([found,hit]);K['route']+=1
   if hit is not None:K['ends at earlier proof']+=1
   # Add only AFTER the endpoint's earlier justification was recorded.
   for v in found[2:-1]:C.add(v,True)
   J.add(s)
  else:U.append(s);K['unresolved']+=1
  if j%20==0:print(n,j,len(L),K,'sec',round(monotonic()-t,3),flush=True);save(j+1)
 print(n,'CONNECTED REUSE',K,'sec',round(monotonic()-t,3),flush=True)
 save(len(L))
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),*sys.argv[5:])
