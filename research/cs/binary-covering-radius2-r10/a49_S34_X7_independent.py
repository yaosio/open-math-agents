"""Independent vectorized integer quotient replay. No shared code with C++."""
import numpy as np
from itertools import product
from time import monotonic
from collections import Counter
def comp(n,k):
 if k==1:yield (n,);return
 for i in range(n+1):
  for tail in comp(n-i,k-1):yield (i,)+tail
def analyze(d):
 q=1<<(9-d);F=np.array([[1-2*((i&j).bit_count()%2) for j in range(q)]for i in range(q)],dtype=np.int16)
 base=np.array([int(i>0 and i&(i-1)==0)for i in range(q)],dtype=np.int16)
 B=np.array([(root,)+tail for root in range(7,19-(9-d))for tail in comp(18-root-(9-d),q-1)],np.int16)+base
 X=B@F;mask=np.all((X[:,1:]!=0)&(abs(X[:,1:])<=12),axis=1);B=B[mask];X=X[mask]
 choices={}
 for x in range(-12,13,2):
  for s in [-1,1]:
   choices[x,s]=[y for y in range(-13+abs(x),14-abs(x))if 8<=x*y<=46 and (s*y)%4==3 and (x*x-4*(x%4==2))*(s*y-3)*(s*y+1)==0]
 count=0;res=[]
 for b,x in zip(B,X):
  for g in range(q):
   dom=[choices[int(x[i]),int(F[g,i])]for i in range(1,q)]
   if not all(dom):continue
   Y=np.array([(31,)+v for v in product(*dom)],np.int16)
   count+=len(Y)
   T=Y@F
   T=T[np.all((T>=0)&(T%q==0),axis=1)]//q
   T=T[T[:,0]>=7]
   for t in T:
    centroid=0
    for i in np.flatnonzero(t%2):centroid^=int(i)
    if centroid!=g:continue
    c=np.array([sum(int(b[j])*int(t[i^j]) for j in range(q))for i in range(q)])
    if np.any(c<512//q) or c[0]<512//q+27 or int(b[0])*int(t[0])>c[0]:continue
    res.append((tuple(map(int,b)),tuple(map(int,t))))
 print(d,'B',len(B),'Y',count,'valid',len(res),flush=True)
 return res
start=monotonic()
assert not analyze(5)
r=analyze(6);assert len(r)==101
print('PASS seconds',monotonic()-start)
