# Restrict graph types to a hull max degree threshold, write exact row masks.
import numpy as np,itertools,sys
from pathlib import Path
p=Path(__file__).resolve().parent.parent
prefix=sys.argv[1];n=int(sys.argv[2]);d=int(sys.argv[3]);stride=512 if n==11 else 64
T=[int(x) for x in (p/(prefix+'_type_dictionary.txt')).read_text().split()]
E=list(itertools.combinations(range(n),2));m=len(E)
B=np.zeros(stride,np.uint64)
for i,z in enumerate(T):
 h={0,1,z>>m} if n==11 else {x for x in range(n) if z>>(m+x)&1}
 deg=max(sum(bool(z>>j&1) for j,e in enumerate(E) if x in e) for x in h)
 if deg>=d:B[i//64]|=np.uint64(1)<<np.uint64(i%64)
A=np.memmap(p/(prefix+'_type_matrix.bin'),dtype='<u8',mode='r').reshape(-1,stride)
o=p/(prefix+'_near'+str(d)+'.bin')
with open(o,'wb') as f:
 for i in range(0,len(A),1000):f.write((A[i:i+1000]&B).tobytes())
print('threshold',d,'types',int(np.bitwise_count(B).sum()),'of',len(T),'rows',len(A),'blocks',(len(T)+63)//64)
