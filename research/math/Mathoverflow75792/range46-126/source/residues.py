"""Exact maximum value at given cost and residue; vectorized int64 for K<=110."""
import numpy as np,time,sys
from frontier import upper

def maxres(K,m):
 assert upper(K)[-1]<2**63
 A=np.zeros((K+1,m),dtype=np.int64);A[1,1%m]=1;r=np.arange(m);S=(r[:,None]+r)%m;P=(r[:,None]*r)%m
 for k in range(2,K+1):
  for a in range(1,k//2+1):
   b=k-a;u=A[a];v=A[b];nz=(u[:,None]>0)&(v>0)
   np.maximum.at(A[k],S.ravel(),np.where(nz,u[:,None]+v,0).ravel())
   np.maximum.at(A[k],P.ravel(),(u[:,None]*v).ravel())
 return A
if __name__=='__main__':
 n=int(sys.argv[1]);K=2*n-1;T=2**n
 for m in map(int,sys.argv[2:]):
  t=time.perf_counter();A=maxres(K,m);print(m,int(A[K,T%m]),T,'refute?',A[K,T%m]<T,'time',time.perf_counter()-t,flush=True);np.save(f'intcomplexity/res-{m}-{K}.npy',A)
