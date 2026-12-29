from itertools import permutations,product
import numpy as np
H=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],dtype=np.int16)
axis=lambda v: tuple(x*v[0] for x in v)
labels=[axis(H[:,i]) for i in (1,2,3)]
P=[]
for p in permutations(range(4)):
 P.append((p,tuple(labels.index(axis(H[list(p),i])) for i in (1,2,3))))
PP=[(p,q) for p,a in P for q,b in P if a==b]
mat=lambda r:np.array([1-2*(r>>i&1) for i in range(16)],dtype=np.int16).reshape((4,4))
code=lambda B:sum((int(x)<0)<<i for i,x in enumerate(B.reshape(-1)))
valid=set()
for r in range(1<<16):
 B=mat(r);X=H@B@H
 if all(X[i,j]==0 for i in (1,2,3) for j in (1,2,3) if i!=j):valid.add(r)
R=[]
while valid:
 r=min(valid);B=mat(r);orb=set()
 for p,q in PP:
  for M in [B,B.T]:
   for z in [1,-1]:orb.add(code(z*M[np.ix_(p,q)]))
 assert orb<=valid
 R.append((r,len(orb)));valid-=orb
print(R);open('cross_reps.txt','w').write(' '.join(str(r) for r,k in R))
