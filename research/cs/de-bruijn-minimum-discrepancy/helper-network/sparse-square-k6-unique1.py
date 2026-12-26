"""Exact certificate: K6 unique-one sparse family, N>=5.
Shared small exact verifier primitives from sparse-square-k6.py.
"""
from pathlib import Path
import runpy
D=runpy.run_path(str(Path(__file__).with_name('sparse-square-k6.py')))
globals().update({k:v for k,v in D.items()if not k.startswith('__')and k not in ('SWITCHES','verify')})
SWITCHES=((1,0,1,0),(0,0,0,0),(0,1,0,1),(0,0,1,1),(0,1,0,1),(0,0,0,1))
def verify(N):
 assert N>=5;p={};Q=[]
 for u,v in product(range(2),repeat=2):Q.append(addorbit(p,(2,1 if u else 0,4 if v else 0)+(0,)*(N-3)))
 for q,(i0,i1,j0,j1)in enumerate(SWITCHES):
  for v,s in enumerate((i0,i1)):
   if s:swap(p,Q[v][q*N+1],Q[2+v][q*N+1])
  for u,s in enumerate((j0,j1)):
   if s:swap(p,Q[2*u][q*N+2],Q[2*u+1][q*N+2])
 z=follow(p,Q[0][0],ONES);assert z[Q[0][N]]==ONES
 x=addorbit(p,(1,)+(0,)*(N-1));y=addorbit(p,(3,)+(0,)*(N-1))
 for q in range(K):swap(p,x[q*N],y[q*N])
 for q in (0,1):swap(p,x[q*N],Q[0][q*N])
 z=follow(p,Q[0][0],ONES)
 U=(0,)+(4,)*(N-4)+(1,5,3);assert free(U);addorbit(p,U)
 assert z[Q[1][4*N+3]]==(1,2,1,1,1,0)
 swap(p,Q[1][4*N+3],U)
 z=follow(p,Q[0][0],ONES);assert all(z[s]==ONES for s in orbit(U));assert len(p)==7*K*N
 return p,z
if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:]or range(5,31)):p,z=verify(N);print(N,len(p),'states PASS')
