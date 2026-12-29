"""All six-set syndrome supports for the specific high-symmetry parity check
containing a known 99-word code; exact affine symmetry quotient."""
from itertools import combinations,product
from collections import Counter
import numpy as np,json,time
F=list(product(range(3),repeat=3));V=np.array(F,dtype=np.int64);N=lambda a:tuple(int(x)*next(int(y) for y in a if y)%3 for x in a)
H=np.array([list(map(int,w)) for w in ['1010212','0110001','0001110']],dtype=np.int64).T
S=set(map(N,H));G=[]
for a,b,c in product(F[1:],repeat=3):
 A=np.array([a,b,c]).T
 M=V@A.T%3
 if len(set(map(tuple,M)))!=27:continue
 if set(N(x) for x in H@A.T%3)!=S:continue
 G.append(M)
assert len(G)==144
maps=np.concatenate([(g[None,:,:]+V[:,None,:])%3 for g in G],axis=0)@np.array([9,3,1],dtype=np.int64)
assert maps.shape==(3888,27)
U={sum(1<<i for i in q) for q in combinations(range(27),6)}
R=[];t=time.monotonic()
ball={0}|{int((d*x%3)@np.array([9,3,1])) for x in H for d in (1,2)}
while U:
 m=min(U);q=[i for i in range(27) if m>>i&1];orb=set(map(int,np.sum(1<<maps[:,q],axis=1)));assert orb<=U;U-=orb
 T=V[q];span=len({tuple((a-b)%3) for a in T for b in T}) # use linear span of differences exact
 B={tuple([0]*3)}
 for z in T[1:]-T[0]:B={tuple((np.array(x)+d*z)%3) for x in B for d in range(3)}
 rowmax=max(sum(int(((z-w)%3)@np.array([9,3,1])) in ball for w in T) for z in V)
 kind='nonspanning' if len(B)<27 else 'packing' if rowmax==6 else 'live'
 R.append(dict(mask=m,T=T.tolist(),orbit=len(orb),kind=kind,rowmax=rowmax))
print('orbits',len(R),'labeled',sum(x['orbit'] for x in R),'kinds',dict(Counter(x['kind'] for x in R)),'sec',time.monotonic()-t)
assert sum(x['orbit'] for x in R)==296010
json.dump(R,open('/tmp/a373-seed6-all-supports.json','w'))
seed=np.array([list(map(int,w)) for w in open('/tmp/a373-fiber-seed-orbseed-2.txt').read().split()]);T=set(tuple(x) for x in seed@H%3);m=sum(1<<F.index(x) for x in T)
q=[i for i in range(27) if m>>i&1];canonical=min(map(int,np.sum(1<<maps[:,q],axis=1)));print('seed99 family canonical',canonical)
