# Target worst pairs that have no common hull-fan graph.
import numpy as np,itertools,json,sys
from pathlib import Path
p=Path(__file__).resolve().parent.parent
prefix=sys.argv[1] if len(sys.argv)>1 else 'nofan10';n=int(sys.argv[2]) if len(sys.argv)>2 else 10
stride=512 if n==11 else 64;m=n*(n-1)//2;E=list(itertools.combinations(range(n),2))
T=[int(x) for x in (p/(prefix+'_type_dictionary.txt')).read_text().split()]
blocks=(len(T)+63)//64;fan=np.zeros(blocks,dtype=np.uint64)
for i,z in enumerate(T):
 h={0,1,z>>m} if n==11 else {x for x in range(n) if z>>(m+x)&1}
 if any(sum(bool(z>>j&1) for j,e in enumerate(E) if x in e)==n-1 for x in h):fan[i//64]|=np.uint64(1)<<np.uint64(i%64)
A=np.memmap(p/(prefix+'_type_matrix.bin'),dtype='<u8',mode='r').reshape(-1,stride)[:,:blocks]
best=10000;best_any=10000;res=[];anypairs=[];nofan=0
for i in range(1,len(A)):
 inter=A[:i]&A[i];f=np.any(inter&fan,axis=1);v=np.bitwise_count(inter).sum(1)
 mn=int(v.min())
 if mn<best_any:
  best_any=mn;anyp=[]
  print('any min',i,mn,flush=True)
 if mn==best_any:
  anyp += [(mn,int(j),i) for j in np.flatnonzero(v==mn)]
 nofan+=int((~f).sum());v[f]=10000
 mn=int(v.min())
 if mn<best:
  best=mn;res=[];print('no-fan min',i,mn,flush=True)
 if mn==best and mn<10000:
  res += [(mn,int(j),i) for j in np.flatnonzero(v==mn)]
 if best_any==0:break
print('RESULT',len(A),'types',len(T),'no-fan',nofan,'min overall',best_any,'min nofan',best,'best pairs',len(res),'sample',res[:20])
(p/(prefix+'_min_nofan.json')).write_text(json.dumps(res))
(p/(prefix+'_min_any.json')).write_text(json.dumps(anyp))
