# Exploratory finite enumeration of attainable 3x3 row-projection covariance
# profiles. Exact integer Frobenius filter; floating interlacing test exploratory.
from itertools import product,combinations_with_replacement
import numpy as np
from fractions import Fraction
T=[(1,1,1),(1,-1,1),(1,1,-1),(1,-1,-1)]
P=[(10,10,18),(10,12,18),(10,14,18),(10,16,16),(12,12,18),(12,14,16),(14,14,14)]
Z=(0,)*6
pairs=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
modes=[]
for t in T:
 s=set()
 for sign in [-1,1]:
  for r in product(*[(0,) if sign*x==1 else (-1,1) for x in t]):s.add(tuple(r[i]*r[j] for i,j in pairs))
 modes.append(s)
cache={}
def sums(i,n):
 if (i,n) in cache:return cache[i,n]
 if not n:return {Z}
 s={tuple(a+b for a,b in zip(x,y)) for x in sums(i,n-1) for y in modes[i]};cache[i,n]=s;return s
for a,b,c in P:
 t=(a+b-c)//2;n=[21-a-b+t,a-t,b-t,t];H=np.array([[21,21-2*a,21-2*b],[21-2*a,21,21-2*c],[21-2*b,21-2*c,21]],dtype=float);L=np.linalg.cholesky(H);iL=np.linalg.inv(L);A=set()
 for miss in range(4):
  if not n[miss]:continue
  s={Z}
  for i in range(4): s={tuple(a+b for a,b in zip(x,y)) for x in s for y in sums(i,n[i]-(i==miss))}
  A|=s
 print((a,b,c),'covariances',len(A),flush=True)
 v=np.array(list(A),dtype=np.float64)*4;C=np.empty((len(v),3,3));
 for j,(r,s) in enumerate(pairs):C[:,r,s]=C[:,s,r]=v[:,j]
 Q=iL@C@iL.T;lam=np.linalg.eigvalsh(Q);ts=lam.sum(axis=1);fr=(lam*lam).sum(axis=1)+(400-ts)**2/18
 # lambda2 and lambda3 of full matrix <= compressed eigenvalues 2,3.
 d=np.maximum(0,20-lam[:,1:]);f=(d*d).sum(axis=1)+d.sum(axis=1)**2/18
 ok=(fr<=8380+1e-7)&(f<=380+1e-7)
 print('frPass',np.count_nonzero(fr<=8380+1e-7),'interlacePass',np.count_nonzero(f<=380+1e-7),'combinedPass',np.count_nonzero(ok),'minVariance',f.min(),flush=True)
