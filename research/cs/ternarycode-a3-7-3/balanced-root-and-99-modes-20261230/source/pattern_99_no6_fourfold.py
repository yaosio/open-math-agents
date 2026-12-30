from itertools import product,combinations
from collections import Counter
import numpy as np
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
C=np.array([list(map(int,l.split())) for l in open('/tmp/a373-switched-99-codes.txt').read().splitlines()[1:]])
W=F[C];bad=np.zeros(len(C),bool)
for p in combinations(range(7),3):
 ids=W[:,:,p]@np.array([9,3,1])
 H=np.stack([np.sum(ids==j,axis=1) for j in range(27)],axis=1);bad|=np.any(H>=6,axis=1)
W=W[~bad]
M=[];Hists=[]
for p in combinations(range(7),4):
 ids=W[:,:,p]@np.array([27,9,3,1]);H=np.stack([np.sum(ids==j,axis=1) for j in range(81)],axis=1)
 M.append(np.sum(H==3,axis=1));Hists.append(np.stack([np.sum(H==v,axis=1) for v in range(4)],axis=1))
M=np.stack(M,axis=1);Hists=np.stack(Hists,axis=1)
print('no6',len(W),'max full3 per four-projection',sorted(Counter(M.max(axis=1)).items()))
print('total full3',sorted(Counter(M.sum(axis=1)).items()))
print('most-full four-projection hist',Counter(tuple(h[i]) for h,i in zip(Hists,M.argmax(axis=1))))
