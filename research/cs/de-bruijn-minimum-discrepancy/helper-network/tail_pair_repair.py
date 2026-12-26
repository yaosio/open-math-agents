"""Targeted repair of the nohead source 0 1^a 2 1^b.
For b=2 split off the exact promoted owner at pump zero; b>=3
permits the direct first-trailing-letter edit to a gap3 halo.
Try explicitly carrying that allowed halo into the marker-3 region,
then search from there rather than spending depth/priority on it.
"""
from connected_reuse_search import *
from affine_containment import contains

def solve(n,limit,tag="tail-pair",retry=False):
 P=Palette();C=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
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
 if retry:
  for s,h,v,p,hit in json.load(open(f'tail-pair-attached-{n}.json')):
   add(cv(h));add(cv(v))
   for X in p[1:-1]:add(cv(X))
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
 Q=[];A=[];U=[];R=[];t=monotonic()
 if retry:
  for s in map(cv,json.load(open(f'tail-pair-unresolved-{n}.json'))):
   j=next(i for i,x in enumerate(s[-1][2])if x)
   Q.append(tuple((a,l,P[:j]+P[j+1:])for a,l,P in s))
   Q.append(tuple((a,l+P[j],P)for a,l,P in s))
 else:
  for s in map(cv,json.load(open(f'nohead-final-unresolved-{n}.json'))):
   if signature(s)[0]!=(1,4,4):continue
   if s[-1][1]==2:
    j=next(i for i,x in enumerate(s[-1][2])if x);Z=tuple((a,l,P[:j]+P[j+1:])for a,l,P in s);V=tuple((a,l+P[j],P)for a,l,P in s);assert contains(Z,PROMO_SOURCE);R.append([Z,PROMO_SOURCE]);Q.append(V)
   else:Q.append(s)
 for j,S in enumerate(Q):
  from compact_pump_contacts import compact_edit
  Z=(0,)*len(S[0][2]);chosen=None
  for H in compact_edit(S):
   if H[0][0]!=0 or gap(H)!=3:continue
   # The original head is a singleton zero. Keep its pump position fixed.
   if H[0][1]!=1 or any(H[0][2]):continue
   V=((3,1,Z),)+H[1:]
   if any(blocked(x)or not permitted(x)[0]or P.conflict(x)is not None for x in (H,V)):continue
   chosen=H,V;break
  if chosen is None:
   U.append(S);print(j,'prefix conflict','sec',round(monotonic()-t,3),flush=True);continue
  H,V=chosen
  assert P.add(H)and P.add(V);found=None
  for T in [V]+sorted(set(compact_orient(V))-{V},key=halo_score,reverse=True):
   p=SH.search_halo(T,P,limit)
   if p:
    # T is a gap-preserving reorientation of V, explicitly recorded.
    hit=C.find(p[-1],True);found=[S,H,V,p,hit];break
  if found:A.append(found);C.add(H,True);C.add(V,True);[C.add(z,True)for z in p[1:-1]]
  else:
   P.index[signature(V)[0]].pop();P.index[signature(H)[0]].pop();U.append(S)
  print(j,'found',bool(found),'sec',round(monotonic()-t,3),flush=True)
 print('TAIL REPAIR',n,'routes',len(A),'promotion reuse',len(R),'unresolved',len(U),round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'{tag}-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'{tag}-unresolved-{n}.json','w'),separators=(',',':'));json.dump(R,open(f'{tag}-promotion-reuse-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),'tail-pair-retry' if len(sys.argv)>3 else 'tail-pair',len(sys.argv)>3)
