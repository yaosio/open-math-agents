import json
from itertools import product,combinations
from collections import Counter
import numpy as np
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
P=np.array(list(product(range(3),repeat=3)),dtype=np.int8)
N=[np.array(a) for a in product(range(3),repeat=3) if any(a) and next(x for x in a if x)==1]
planes=np.stack([(P@a)%3==b for a in N for b in range(3)])
weights=np.array([np.count_nonzero(a) for a in N for b in range(3)])
for label,C in [('switched',np.array([list(map(int,l.split())) for l in open('/tmp/a373-switched-99-codes.txt').read().splitlines()[1:]])),('recombined',np.array(json.load(open('/tmp/a373-recombined-99-codes.json'))))]:
 best=np.full(len(C),10);count=np.zeros(len(C),int);wfound={j:np.zeros(len(C),bool) for j in (1,2,3)}
 W=F[C]
 for p in combinations(range(7),3):
  ids=W[:,:,p]@np.array([9,3,1])
  H=np.stack([np.sum(ids==j,axis=1) for j in range(27)],axis=1)
  ok=np.all((H==3)|(H==4),axis=1)
  count+=ok
  if not np.any(ok):continue
  # nine points per set; exchanges = 9-intersection.
  low=(H[ok]==3).astype(int);match=low@planes.T.astype(int)
  best[ok]=np.minimum(best[ok],9-match.max(axis=1))
  for j in wfound:wfound[j][ok]|=np.any(match[:,weights==j]==9,axis=1)
 print(label,len(C),'balanced',int(np.count_nonzero(count)), 'balanced count min/max/median',count.min(),count.max(),np.median(count))
 print('distance to closest plane',sorted(Counter(best).items()),'normal weights',{j:int(v.sum()) for j,v in wfound.items()})
