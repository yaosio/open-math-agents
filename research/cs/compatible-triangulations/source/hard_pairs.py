# Target the lowest-flexibility order types rather than enumerate all pairs.
# Exact bitset intersections of each minimal-size candidate with all rows.
import numpy as np,json
from pathlib import Path
p=Path(__file__).resolve().parent.parent
A=np.memmap(p/'tri_type_matrix.bin',mode='r',dtype='<u8').reshape(-1,64)[:,:8]
counts=np.bitwise_count(A).sum(1)
I=np.argsort(counts)[:400]
res=[];best=10000
for i in I:
 v=np.bitwise_count(A&A[i]).sum(1);v[i]=10000
 mn=int(v.min())
 if mn<best:
  best=mn;print('new best',i,counts[i],best,flush=True)
 for j in np.flatnonzero(v<=min(2,best)):
  if i<j:res.append((int(v[j]),int(i),int(j)))
res=sorted(set(res));print('hard pairs',len(res),'best',res[:20])
(p/'hard_pairs.json').write_text(json.dumps(res))
