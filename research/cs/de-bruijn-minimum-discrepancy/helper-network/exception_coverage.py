"""Coverage reconstruction for exception sources. Include old exact
private/direct routes as well as new palette-compatible paths. Use the
small overlapping cone cover and only then residue sub-cones; do not
mistake failure of one broad affine inclusion test for a missing point.
"""
from merge_exception_palettes import *
from exception_residue_rotate import residue_split

def run(n,deep=False,prefix="merged",only="all",outprefix="exception-coverage"):
 t=monotonic();J=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def blocked(V):return might_core(V)or any(may_collide(V,T)for T in I[signature(V)[0]])
 C=Counter()
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json'):
  for H in json.load(open(f)):J.add(cv(H[0]));C['nohead old']+=1
 for S,T,V,H in json.load(open('collision-source-exception-residue-private-attached.json')):
  # Full independent route replay already verified these contacts;
  # no unreserved star color is imposed by a private endpoint.
  J.add(cv(S));C['private old']+=1
 for S,H in json.load(open('collision-source-exception-residue-attached.json')):
  S,H=cv(S),cv(H);r=route(S)or rotated_route(S)
  if not r or r[0]!=H:continue
  if blocked(H):C['direct blocked']+=1;continue
  J.add(S);C['direct old']+=1
 for stem,k,H in json.load(open(f'{prefix}-exception-attached-{n}.json')):J.add(cv(H[0]));C['new verified']+=1
 if Path(f'promotion-universal-path-{n}.json').exists():
  from connected_reuse_search import PROMO_SOURCE,PROMO_OWNER
  J.add(PROMO_SOURCE);J.add(PROMO_OWNER);C['special promotion']+=2
 print('index',C,'sec',round(monotonic()-t,3),flush=True)
 @lru_cache(maxsize=250000)
 def covered(S):return all_core(S)or J.find(S)is not None
 for kind in (('nohead','collision-source')if only=='all' else (only,)):
  S=[cv(s)for s in json.load(open(kind+'-symbolic-bases.json'))];F=[];C=Counter()
  for j,s in enumerate(S):
   if covered(s):C['whole known']+=1;continue
   miss=[]
   for V in cover(s):
    if covered(V):C['cone known']+=1;continue
    L=list(cover(V))if deep else [V]
    for W in L:
     if covered(W):C['subcone known']+=1;continue
     if not deep:miss.append(W);continue
     for R in residue_split(W):
      if covered(R):C['residue known']+=1
      else:miss.append(R)
   if miss:F.extend(miss);C['source unresolved']+=1
   else:C['source covered']+=1
   if j%100==0:print(n,kind,j,C,'sec',round(monotonic()-t,3),flush=True)
  print(n,kind,'COVERAGE',C,'unresolved distinct',len(set(F)),'sec',round(monotonic()-t,3),flush=True)
  json.dump(sorted(set(F)),open(f'{outprefix}-{kind}-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':run(int(sys.argv[1]),bool(int(sys.argv[2])),*sys.argv[3:])
