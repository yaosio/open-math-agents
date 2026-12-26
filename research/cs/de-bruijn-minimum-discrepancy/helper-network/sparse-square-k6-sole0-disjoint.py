"""K6 sole-zero alternate square, disjoint from all ordinary binary-marker orbits.
Exact finite replay, symbolic pumping in large-alphabet-sparse-square.md.
"""
from pathlib import Path
import runpy
D=runpy.run_path(str(Path(__file__).with_name('sparse-square-k6.py')))
globals().update({k:v for k,v in D.items()if not k.startswith('__')and k not in ('SWITCHES','verify')})
SWITCHES=((1,0,0,0),(1,0,1,0),(0,1,0,1),(0,0,0,1),(0,0,0,1),(0,1,0,1))
def verify(N):
 assert N>=5;p={};Q=[]
 for u,v in product(range(2),repeat=2):Q.append(addorbit(p,(2,4 if u else 0,5 if v else 1)+(1,)*(N-3)))
 for q,(i0,i1,j0,j1)in enumerate(SWITCHES):
  for v,s in enumerate((i0,i1)):
   if s:swap(p,Q[v][q*N+1],Q[2+v][q*N+1])
  for u,s in enumerate((j0,j1)):
   if s:swap(p,Q[2*u][q*N+2],Q[2*u+1][q*N+2])
 z=follow(p,Q[0][0],ONES);assert z[Q[0][3*N]]==ONES
 x=addorbit(p,(1,0)+(1,)*(N-2));y=addorbit(p,(3,0)+(1,)*(N-2))
 for q in range(K):swap(p,x[q*N],y[q*N])
 for q in (0,3):swap(p,x[q*N],Q[0][q*N])
 z=follow(p,Q[0][0],ONES)
 V=(3,5)+(1,)*(N-3)+(3,);V1=(3,5,4)+(1,)*(N-4)+(3,);V2=(2,5,4)+(1,)*(N-4)+(3,);U=(2,5,4)+(1,)*(N-4)+(0,)
 for s in (V,V1,V2,U):assert free(s);addorbit(p,s)
 swap(p,Q[1][1],V)
 # V star anchor3, depth4. 1->4 rotates position2 then translates q2.
 swap(p,trans(orbit(V)[2],2),trans(orbit(V1)[2],2))
 # V1 depth1, first3->2 translates q3.
 swap(p,trans(V1,3),trans(V2,3))
 # V2 depth0, last3->0 rotates last position then translates q2.
 swap(p,trans(orbit(V2)[N-1],2),trans(orbit(U)[N-1],2))
 z=follow(p,Q[0][0],ONES)
 assert all(z[s]==star(3,4)for s in orbit(V))and all(z[s]==star(3,1)for s in orbit(V1))and all(z[s]==star(3,0)for s in orbit(V2))and all(z[s]==ONES for s in orbit(U));assert len(p)==10*K*N
 return p,z
if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:]or range(5,31)):p,z=verify(N);print(N,len(p),'states PASS')
