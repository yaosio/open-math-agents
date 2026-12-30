"""Explore extension of valid 99-code FIVE-coordinate projections, allowing
both omitted symbols to be recolored from scratch. Sphere-screen each
possible new 5-prefix, dedup exact prefix sets; no nonexistence claim.
"""
import itertools as I,json,sys,numpy as np,time
V=np.array(list(I.product(range(3),repeat=5)),dtype=np.int8)
W=np.array(list(I.product(range(3),repeat=7)),dtype=np.int8);L=np.array([81,27,9,3,1])
D=np.count_nonzero(V[:,None,:]!=V[None,:,:],axis=2);A=(D==1).astype(np.int16);nb=np.array([np.flatnonzero(x) for x in A])
parents=sorted({tuple(sorted(a)) for f in sys.argv[2:] for a in json.load(open(f))}); TT=list(I.combinations(range(7),5))
seen=set();out=[];t0=time.monotonic();cnt=0;eligible=0;empty=0
for p,code in enumerate(parents):
 X=W[list(code)];assert X.shape==(99,7) and np.all(np.count_nonzero(X[:,None,:]!=X[None,:,:],axis=2)[np.triu_indices(99,1)]>=3)
 for ti,T in enumerate(TT):
  z=X[:,T]@L;assert len(set(z))==99
  key=tuple(sorted(z.tolist()))
  if key in seen:continue
  seen.add(key);cnt+=1;occ=np.zeros(243,dtype=np.int16);occ[z]=1
  deg=A@occ;assert np.all(deg<=9-5*occ)
  # x goes from unoccupied to occupied => deg[x]<=4, increases all
  # 10 neighbors by one, each must have current slack at least1.
  slack=9-5*occ-deg
  ok=np.flatnonzero((occ==0)&(deg<=4)&np.all(slack[nb]>=1,axis=1))
  if not len(ok):empty+=1
  for x in ok:
   eligible+=1
   out.append((tuple(sorted(key+(int(x),))),p,ti,int(x)))
 if p%100==0:print('parents',p+1,'distinct',cnt,'empty',empty,'eligible',eligible,'seconds',round(time.monotonic()-t0,2),flush=True)
print('parents',len(parents),'distinct',cnt,'empty',empty,'eligible',eligible,'seconds',round(time.monotonic()-t0,2),flush=True)
# Dedup full projected100 sets; retain one coordinate placement and parent for phase hints.
D={z[0]:z[1:] for z in out}
print('distinct 100 projected sets',len(D),flush=True)
json.dump(dict(parents=parents,projections=TT,candidates=list(D.values())),open(sys.argv[1],'w'),separators=(',',':'))
