"""K6 all-zero binary tail, q-dependent disjoint two-orbit repair.
Exact finite base plus monotone pumping; independent local verifier.
"""
from pathlib import Path
import runpy
D=runpy.run_path(str(Path(__file__).with_name('sparse-square-k6.py')))
globals().update({k:v for k,v in D.items()if not k.startswith('__')and k not in ('SWITCHES','verify')})
def verify(N):
 assert N>=5;p={}
 X=addorbit(p,(1,)+(0,)*(N-1));Y=addorbit(p,(3,)+(0,)*(N-1));W=addorbit(p,(2,)+(0,)*(N-1))
 for q in range(K):swap(p,X[q*N],Y[q*N])
 for q in(0,1):swap(p,X[q*N],W[q*N])
 P=addorbit(p,(2,)+(0,)*(N-3)+(3,1));Q=addorbit(p,(4,)+(0,)*(N-3)+(3,1))
 for q in(0,2,4):swap(p,P[q*N],Q[q*N])
 swap(p,Q[4*N],W[4*N+2]);z=follow(p,W[0],ONES)
 assert z[Q[4*N]]==(1,1,1,0,1,2)
 U=(2,)+(0,)*(N-4)+(3,1,5);assert free(U);addorbit(p,U)
 assert transfer(z[Q[1]],Q[1][0],U[0])==ONES
 swap(p,Q[1],U);z=follow(p,W[0],ONES);assert all(z[s]==ONES for s in orbit(U));assert len(p)==6*K*N
 return p,z
if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:]or[5,6,7,8,10,30,100]):p,z=verify(N);print(N,len(p),'states PASS')
