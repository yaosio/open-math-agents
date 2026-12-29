"""Independent literal-distance orbit and pair replay for affine_two_outliers_exact.py; no SAT or clique implementation needed."""
from itertools import product,permutations,combinations
import numpy as np
W=np.array(list(product(range(3),repeat=5)),dtype=np.int8);base=np.array([[0,0,0,0,0],[0,1,2,2,1],[1,2,2,1,0],[2,2,1,0,1],[2,1,0,1,2],[1,0,1,2,2],[0,2,1,1,2],[2,1,1,2,0],[1,1,2,0,2],[1,2,0,2,1],[2,0,2,1,1]],dtype=np.int8)
assert len(np.unique(base,axis=0))==11 and min(np.count_nonzero(base[i]!=base[j]) for i,j in combinations(range(11),2))>=3 and np.all(base.sum(axis=1)%3==0)
pow3=3**np.arange(4,-1,-1);images=[set() for s in range(3)]
for p in permutations(range(5)):
 for t in W:
  s=int(t.sum()%3);images[s].add(tuple(sorted(((base[:,p]+t)%3)@pow3)))
assert list(map(len,images))==[486,486,486]
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2);W6=[np.insert(W,i,a,axis=1) for i in range(6) for a in range(3)]
Z=sorted({tuple(sorted(z)) for z in product(range(3),repeat=6) if sum(z)%3!=1 and sum(x!=0 for x in z)>=3});assert len(Z)==15
stats=[]
for z in Z:
 best=None
 for i in range(6):
  pools=[];lists=[]
  for a in range(3):
   X=W6[3*i+a];allowed=(np.count_nonzero(X,axis=1)>=3)&(np.count_nonzero(X!=z,axis=1)>=3)&(X.sum(axis=1)%3==1);pools.append(allowed)
   lists.append([v for v in images[(1-a)%3] if allowed[list(v)].all()])
  raw=sum(len(lists[a])*len(lists[b]) for a,b in combinations(range(3),2))
  if best is None or raw<best[0]:best=(raw,i,pools,lists)
 raw,i,pools,lists=best;compatible=0;largest=0
 for a,b in combinations(range(3),2):
  c=3-a-b
  for A in lists[a]:
   for B in lists[b]:
    if (D[np.ix_(A,B)]<2).any():continue
    compatible+=1;coverage=(D[:,list(A)+list(B)]>=2).all(axis=1)&pools[c];largest=max(largest,int(coverage.sum()))
 print(''.join(map(str,z)),raw,compatible,'largest third candidate pool',largest,flush=True)
 assert largest<10;stats.append((raw,compatible,largest))
print('all 15 outlier types excluded by literal pair replay; total pairs',sum(x[0] for x in stats),'compatible',sum(x[1] for x in stats),'max pool',max(x[2] for x in stats))
