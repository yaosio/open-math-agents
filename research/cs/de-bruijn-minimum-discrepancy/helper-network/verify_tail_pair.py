from tail_pair_repair import *
from verify_halo_paths import edit,endpoint
from affine_containment import contains

def verify(n,tag):
 P=Palette();C=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 def blocked(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 def add(v):assert P.add(v);C.add(v,True)
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json'):
  if not Path(f).exists():continue
  for p in json.load(open(f)):
   for v in p[1::2]if 'canonical' in f else p[1:-1]:add(cv(v))
 for stem,k,p in json.load(open(f'merged-fullnohead-exception-attached-{n}.json')):
  for v in p[2:-1]:add(cv(v))
 for p,hit in json.load(open(f'nohead-final-verified-{n}.json')):
  for v in p[2:-1]:add(cv(v))
 assert P.add(PROMO)
 for s,p,hit in json.load(open(f'promotion-attached-{n}.json')):
  for v in p[1:-1]:add(cv(v))
 for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:add(cv(v))
 T=monotonic();K=Counter()
 for name in ('tail-pair',tag)if tag!='tail-pair' else (tag,):
  for s,h,v,p,hit in json.load(open(f'{name}-attached-{n}.json')):
   S,H,V=map(cv,(s,h,v));U,*W=map(cv,p);assert edit(S,H)and edit(H,V)and gap(S)==0
   assert same(V,U)and gap(V)==gap(U)
   for X in (H,V):assert permitted(X)[0]and not blocked(X)and P.add(X)
   T0=U
   for X in W[:-1]:assert edit(T0,X)and permitted(X)[0]and not blocked(X)and P.add(X);T0=X
   E=W[-1];assert same(T0,E)and gap(T0)==gap(E)and not blocked(E)
   if hit is not None:
    h=cv(hit);assert contains(E,h)and gap(E)==gap(h)and C.find(E,True)is not None
   else:assert (source_forall(*expand_base(E))and exact_audit(E)[0])or endpoint(E)
   for X in [H,V]+W[:-1]:C.add(X,True)
   K['verified route']+=1
  for s,h in json.load(open(f'{name}-promotion-reuse-{n}.json')):assert contains(cv(s),PROMO_SOURCE);K['promotion reuse']+=1
 print(n,tag,'REPLAY',K,'sec',round(monotonic()-T,3),flush=True)
if __name__=='__main__':verify(int(sys.argv[1]),sys.argv[2])
