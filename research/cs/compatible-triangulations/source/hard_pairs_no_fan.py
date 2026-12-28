# Focus on pairs that defeat the entire hull-universal fan subclass,
# not just low overall intersection. Exact type masks.
import numpy as np,itertools,json
from pathlib import Path
p=Path(__file__).resolve().parent.parent
types=[int(x) for x in (p/'tri_type_dictionary.txt').read_text().split()]
m=36;n=9;E=list(itertools.combinations(range(n),2))
fan=np.zeros(8,dtype=np.uint64)
for i,z in enumerate(types):
 h=[x for x in range(n) if z>>(m+x)&1]
 if any(sum(bool(z>>j&1) for j,e in enumerate(E) if x in e)==n-1 for x in h):
  fan[i//64]|=np.uint64(1)<<np.uint64(i%64)
print('fan types',int(np.bitwise_count(fan).sum()),'of',len(types))
A=np.memmap(p/'tri_type_matrix.bin',mode='r',dtype='<u8').reshape(-1,64)[:,:8]
counts=np.bitwise_count(A).sum(1);I=np.argsort(counts)[:1000]
best=10000;res=[];nofan=0
for i in I:
 inter=A&A[i];f=np.any(inter&fan,axis=1);v=np.bitwise_count(inter).sum(1)
 nofan+=int((~f).sum());v[f]=10000;v[i]=10000
 mn=int(v.min())
 if mn<best:
  best=mn;res=[];print('new best',i,counts[i],best,flush=True)
 if mn==best:
  for j in np.flatnonzero(v==best):res.append((best,int(i),int(j)))
res=sorted(set((k,min(i,j),max(i,j)) for k,i,j in res))
print('no-fan ordered pairs',nofan,'best',best,'pairs',len(res),'sample',res[:30])
(p/'hard_no_fan.json').write_text(json.dumps(res))
