from itertools import product,combinations
from collections import Counter
import numpy as np
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);P=list(combinations(range(7),3))
C=np.array([list(map(int,l.split())) for l in open('/tmp/a373-switched-99-codes.txt').read().splitlines()[1:]])
W=F[C];K=[]
for p in P:
 ids=W[:,:,p]@np.array([9,3,1]);h=np.stack([np.sum(ids==j,axis=1) for j in range(27)],axis=1)
 K.append(np.sum(h>=6,axis=1))
K=np.stack(K,axis=1);M=Counter();T=Counter();I=Counter()
for row in K:
 if sum(row)<24:continue
 A=[P[j] for j in np.flatnonzero(row==6)]
 M[tuple(sorted((int(x) for x in row if x),reverse=True))]+=1
 inter=set(A[0]).intersection(*map(set,A[1:])) if A else set()
 T[len(inter)]+=1
 I[tuple(sorted(sum(i in p for p in A) for i in range(7)))]+=1
print('size patterns',M)
print('common coordinates across six-fold projections',T)
print('coordinate occurrence histograms',I)
