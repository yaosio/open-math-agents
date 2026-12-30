from itertools import product,combinations,permutations
from collections import Counter
from functools import lru_cache
import numpy as np
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);P=list(combinations(range(7),3));Q=list(product(range(3),repeat=3));I={v:i for i,v in enumerate(Q)}
C=np.array([list(map(int,l.split())) for l in open('/tmp/a373-switched-99-codes.txt').read().splitlines()[1:]])
W=F[C];Hs=[]
for p in P:
 ids=W[:,:,p]@np.array([9,3,1]);Hs.append(np.stack([np.sum(ids==j,axis=1) for j in range(27)],axis=1))
K=np.stack([np.sum(h>=6,axis=1) for h in Hs],axis=1)
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
Gs=[]
for pi in permutations(range(3)):
 for s in product(list(permutations(range(3))),repeat=3):
  Gs.append(tuple(I[tuple(s[i][q[pi[i]]] for i in range(3))] for q in Q))
@lru_cache(None)
def can(H):return min(tuple(sorted(g[j] for j in H)) for g in Gs)
r=Counter();four=Counter();shapes=Counter();examples=[]
for u,k in enumerate(K):
 if sum(k)<24:continue
 A=[P[j] for j in np.flatnonzero(k==6)];B=tuple(sorted(set(sum((list(p) for p in A),[]))))
 assert len(B)==4 and len(A)==4
 # use explicit row shape
 ids=W[u][:,B]@np.array([27,9,3,1])
 q=np.bincount(ids,minlength=81);four[tuple(np.bincount(q,minlength=4))]+=1
 local=[]
 for j in np.flatnonzero(k==6):
  H=tuple(map(int,np.flatnonzero(Hs[j][u]==6)));z=can(H);r[z]+=1;local.append(z)
 shapes[tuple(sorted(local))]+=1
 if len(examples)<3:examples.append((u,B,A,local))
print('4D occupancies',four)
print('six-heavy orbit counts')
for k,v in r.most_common(): print(k,v,'pairs',Counter(D(Q[i],Q[j]) for i,j in combinations(k,2)))
print('grouped orbit patterns',shapes)
print('examples',examples)
