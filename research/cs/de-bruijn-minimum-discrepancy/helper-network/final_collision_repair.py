"""Last refined collision-leaf search after global replay. Protect the
completed nohead and promoted network and all verified earlier collision
routes. Try cheap direct contacts over all distinct gap-zero phases,
then short/heavier halo paths. Split only genuinely stubborn low-count
pump runs (base <=3); these often expose a previously unavailable edit.
"""
from global_collision_replay import *
from compact_pump_contacts import compact_orient,compact_edit

def seed(n):
 P=Palette();C=Inclusion();J=Inclusion()
 def add(v):assert P.add(v);C.add(v,True)
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for p in json.load(open(f)):
   if f.startswith('nohead'):J.add(cv(p[0]))
   for v in p[1::2]if 'canonical' in f else p[1:-1]:add(cv(v))
 baseline='merged-repaired'if Path(f'merged-repaired-exception-attached-{n}.json').exists()else 'merged-fullnohead'
 for stem,k,p in json.load(open(f'{baseline}-exception-attached-{n}.json')):
  J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
 if baseline=='merged-repaired':
  kept=cv(json.load(open(f'special-kept-private-{n}.json')));assert source_forall(*expand_base(kept))and exact_audit(kept)[0];add(kept)
 assert P.add(PROMO);J.add(PROMO_SOURCE);J.add(PROMO_OWNER)
 for s,p,hit in json.load(open(f'promotion-attached-{n}.json')):[add(cv(v))for v in p[1:-1]]
 for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:add(cv(v))
 if n==7:
  for p,hit in json.load(open('nohead-final-verified-7.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
  for tag in ('tail-pair','tail-pair-retry'):
   for s,h,v,p,hit in json.load(open(f'{tag}-attached-7.json')):J.add(cv(s));[add(cv(x))for x in [h,v]+p[1:-1]]
   for s,h in json.load(open(f'{tag}-promotion-reuse-7.json')):assert contains(cv(s),PROMO_SOURCE);J.add(cv(s))
  for p in json.load(open('nohead-other-globally-verified-7.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
 else:
  for p,hit in json.load(open('broad-conflict-verified-5.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
  for kind,p in json.load(open('nohead-donor-verified-5.json')):
   if kind=='regular':J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
   elif kind=='tail':s,h,v,W,hit=p;J.add(cv(s));[add(cv(x))for x in [h,v]+W[1:-1]]
   elif kind=='explicit':J.add(cv(p[0]));[add(cv(x))for x in p[1:]]
 for tag,p,hit in json.load(open(f'global-collision-verified-{n}.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
 return P,C,J

def split_low(S):
 for a,l,P in S:
  if l>3 or not any(P):continue
  j=next(i for i,p in enumerate(P)if p);Z=tuple((a,l,P[:j]+P[j+1:])for a,l,P in S);V=tuple((a,l+P[j],P)for a,l,P in S)
  yield from split_low(Z);yield from split_low(V);return
 yield S

def solve(n,cap):
 P,C,J=seed(n);B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 for q in json.load(open('collision-source-exception-residue-private-attached.json')):
  if not block(cv(q[2])):J.add(cv(q[0]))
 for s,h in json.load(open('collision-source-exception-residue-attached.json')):
  if not block(cv(h)):J.add(cv(s))
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 def terminal(S):
  if block(S):return None
  h=private_same(S)
  if h is not None:return h
  if exact_audit(S)[0]:
   h=orig_terminal(S)
   if h is not None:return h
  if C.find(S,True)is not None:return S
  return None
 SH.terminal=terminal;SH.hub_compatible=lambda S:not block(S)and orig_compatible(S);SH.reserve_audit=permitted
 K=Counter();A=[];U=[];R=[];t=monotonic()
 def attempt(S,heavy=False):
  if active_core(S,n):K['core']+=1;return True
  hit=J.find(S)
  if hit is not None:R.append([S,hit]);K['reuse']+=1;return True
  Vs=sorted(set(compact_orient(S))-{S},key=halo_score,reverse=True);L=[S]+Vs
  # Cheap direct scan, then increasingly strong short paths.
  for lim,starts in ((0,L),(8,L[:8]),(20,L[:8]),(12,L)) if not heavy else ((0,L),(12,L[:10]),(25,L),(80,L[:10])):
   for V in starts:
    h=SH.search_halo(V,P,lim)
    if h:
     hit=C.find(h[-1],True);A.append([[S]+h,hit]);J.add(S)
     for v in h[1:-1]:C.add(v,True)
     K['route']+=1
     if hit:K['prior endpoint']+=1
     return True
  return False
 def save(j):
  for k,L in [('attached',A),('unresolved',U),('reuse',R)]:json.dump(L,open(f'collision-final-{k}-{n}.json','w'),separators=(',',':'))
  json.dump({'processed':j,'counts':dict(K)},open(f'collision-final-progress-{n}.json','w'))
 S=sorted(map(cv,json.load(open(f'global-collision-unresolved-{n}.json'))),key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s));print(n,'final families',len(S),flush=True)
 for j,s in enumerate(S[:cap]):
  if not attempt(s):
   V=list(split_low(s));K['split']+=1
   for w in V:
    if not attempt(w,True):U.append(w);K['unresolved']+=1
  print(n,j,len(S),K,'sec',round(monotonic()-t,3),flush=True);save(j+1)
 print(n,'FINAL COLLISION',K,'sec',round(monotonic()-t,3),flush=True)
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]))
