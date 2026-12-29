"""Global 6D puncture support master. Necessary constraints only; every
100 code has min-distance-3 pair by Singleton (else <=81), omit one of
its differing coordinates and normalize the remaining pair to 000000,
110000. Distance-one pairs and radius-one ball occupancy <=3, plus all nonball K4s.
"""
from itertools import product,combinations
import numpy as np
from cnf_counter import CNF
F=np.array(list(product(range(3), repeat=6)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
N=len(F);C=CNF(N);X=list(range(1,N+1))
C.add(X[0]);C.add(X[324])
# In each 3x3 tail block (first four trits fixed), pair distance>=2
# forces at most three points, like a partial permutation matrix.
groups=[]
for i in range(0,N,9):
 q=X[i:i+9];C.atmost(q,3)
 groups.append([C.count(q,j) for j in range(1,4)])
C.exact_groups(groups,100)
for i in range(N):
 for j in np.flatnonzero(D[i]==1):
  if j>i:C.add(-X[i],-X[j])
 C.atmost([X[j] for j in np.flatnonzero(D[i]<=1)],3)
print("base",C.n,len(C.C),flush=True)
# All nonball K4s: even/odd parity tetrahedra on binary 3-cubes.
for cc in combinations(range(6),3):
 rest=tuple(j for j in range(6) if j not in cc)
 for rr in product(range(3),repeat=3):
  for pairs in product(list(combinations(range(3),2)),repeat=3):
   for parity in range(2):
    t=[]
    for u in product(range(2),repeat=3):
     if sum(u)%2!=parity:continue
     v=[0]*6
     for j,a in zip(rest,rr):v[j]=a
     for j,a,b in zip(cc,pairs,u):v[j]=a[b]
     idx=0
     for a in v:idx=3*idx+a
     t.append(X[idx])
    C.add(*[-x for x in t])
C.dump('/tmp/a373-puncture6-grouped-master.cnf')
print('vars',C.n,'clauses',len(C.C),flush=True)
