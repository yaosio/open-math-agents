"""Independent quotient test: canonicalize B under GL via ordered basis of occupied fibres."""
from itertools import product
from functools import lru_cache
from collections import Counter
import time
def solve(d,L):
 q=1<<(9-d)
 @lru_cache(1024)
 def f(B):return tuple(sum((-1 if (i&j).bit_count()%2 else 1)*v for j,v in enumerate(B))for i in range(q))
 choices={x:tuple(y for y in range(1,14-x,2)if 2*L-46<=x*y<=46)for x in range(4,11,2)}
 # B nonzero support spans quotient because B affine rank9. Can choose basis with all coordinate fibres occupied.
 # This necessary condition alone already removes most distributions; no ordering required.
 basis={1<<i for i in range(9-d)}
 B=[0]*q
 for k in basis:B[k]=1
 seen=0;valid=0;start=time.monotonic()
 def dfs(i,left):
  nonlocal seen,valid
  if i==q-1:
   B[i]+=left
   x=f(tuple(B));seen+=1
   if all(choices.get(v) for v in x[1:]):
    for Y in product(*(choices[v] for v in x[1:])):
     tt=f((31,)+Y)
     if any(v<0 or v%q for v in tt):continue
     T=tuple(v//q for v in tt)
     if T[0]<8:continue
     cross=tuple(sum(B[j]*T[j^k]for j in range(q))for k in range(q))
     if any(v<512//q for v in cross):continue
     if cross[0]<512//q+L or B[0]*T[0]>cross[0]:continue
     valid+=1
   B[i]-=left;return
  for a in range(left+1):
   B[i]+=a;dfs(i+1,left-a);B[i]-=a
 for b0 in range(8,19-len(basis)):
  B[0]=b0;dfs(1,18-b0-len(basis))
 print(d,L,'B candidates',seen,'valid',valid,'sec',round(time.monotonic()-start,4),flush=True)
 return valid
for d,L in [(5,38),(6,38),(6,35)]:assert solve(d,L)==0
print('PASS')
