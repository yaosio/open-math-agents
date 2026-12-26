"""Independent exact replay/coverage for the universal special promotion.
The promoted gap3 orbit has one displaced private orientation (gap1).
All predecessors have separate paths to rich/hub or previously verified
paths. Only THEN use the universal two-edit promoted path to a compatible
private helper; its sorting is now safe even if it ends at a predecessor.
"""
from promotion_repair import *
from affine_containment import Inclusion,contains
from verify_halo_paths import edit,endpoint
from collections import Counter

def verify(n):
 t=monotonic();unique_private();Q=near();P=Palette();C=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 def block(V):return might_core(V)or may_collide(V,H)or any(may_collide(V,T)for T in I[signature(V)[0]])
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for p in json.load(open(f)):
   for s in p[1::2]if 'canonical' in f else p[1:-1]:
    V=cv(s);assert not may_collide(V,H)and P.add(V);C.add(V,True)
 for stem,k,p in json.load(open(f'merged-exception-attached-{n}.json')):
  for s in p[2:-1]:
   V=cv(s);assert not may_collide(V,H)and P.add(V)
 assert P.add(H);assert edit(S1,H)and gap(S1)==0 and gap(H)==3
 A=json.load(open(f'promotion-attached-{n}.json'));covered=set();cnt=0
 for i,(s,p,hit)in enumerate(A):
  S=cv(s);T,*W=map(cv,p);assert same(S,T)and gap(S)==gap(T)
  for V in W[:-1]:
   assert edit(T,V)and exact_audit(V)[0]and not block(V)and P.add(V),(n,i,V)
   T=V;cnt+=1
  E=W[-1];assert same(T,E)and gap(T)==gap(E)
  if hit is not None:
   hit=cv(hit);assert contains(E,hit)and gap(E)==gap(hit)and C.find(E,True)is not None
  else:assert endpoint(E),(n,i,E)
  for V in map(cv,p[1:-1]):C.add(V,True)
  covered.add(S)
 # Every predecessor family and every owner residue must be handled.
 for s in Q:
  if s in covered:continue
  assert all(v in covered for v in residue_split(s)),('missing predecessor',n,s)
 assert all(s in covered for s in residue_split(S2)),('missing owner',n)
 # Now the generic sorting network with the promoted orbit excluded
 # has all its additional roots. One unconditional 2-edit route
 # brings the promoted gap3 orbit to a compatible private helper.
 V=((3,1,(0,)),(1,13,(1,)),(2,1,(0,)),(4,1,(0,)),(1,1,(0,)))
 W=((3,1,(0,)),(1,13,(1,)),(2,1,(0,)),(0,1,(0,)),(1,1,(0,)))
 assert edit(H,V)and edit(V,W)and not block(V)and not block(W)
 assert exact_audit(V)[0]and exact_audit(W)[0]and P.add(V)and P.add(W) and private_same(W)is not None
 print(n,'PROMOTION ALL COVERED',len(Q),'predecessor families,5 owner residues,universal promoted route;',len(A),'auxiliary paths',cnt+2,'edits replayed in',round(monotonic()-t,3),'seconds',flush=True)
 json.dump([H,V,W],open(f'promotion-universal-path-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':verify(int(sys.argv[1]))
