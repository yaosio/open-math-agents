"""Exact sample verifier for complementary two-zero insertion square.
Source x=(1,1^m,0,0,0^p,1,0^r), p>=0,r>=1 excluding p=0,r=1.
All-length argument in k6-insertion-two-zero.md.
"""
from pathlib import Path
import runpy
D=runpy.run_path(str(Path(__file__).with_name('sparse-square-k6.py')))
globals().update({k:v for k,v in D.items()if not k.startswith('__')and k not in ('SWITCHES','verify')})
SWITCHES=((1,0,0,0),(1,0,1,0),(0,1,0,0),(0,0,0,0),(0,0,0,1),(0,1,0,1))
def verify(m,p,r):
 assert m>=0 and p>=0 and r>=1
 N=m+p+r+4;I=m+1;J=I+1;P={};Q=[]
 for u,v in product(range(2),repeat=2):Q.append(addorbit(P,(2,)+(1,)*m+(3 if u else 0,5 if v else 0)+(0,)*p+(1,)+(0,)*r))
 for q,(i0,i1,j0,j1)in enumerate(SWITCHES):
  for v,s in enumerate((i0,i1)):
   if s:swap(P,Q[v][q*N+I],Q[2+v][q*N+I])
  for u,s in enumerate((j0,j1)):
   if s:swap(P,Q[2*u][q*N+J],Q[2*u+1][q*N+J])
 z=follow(P,Q[0][0],ONES);assert z[Q[0][3*N]]==ONES
 tail=(1,)*m+(0,)*(p+2)+(1,)+(0,)*r;x=addorbit(P,(1,)+tail);y=addorbit(P,(3,)+tail)
 for q in range(K):swap(P,x[q*N],y[q*N])
 for q in (0,3):swap(P,x[q*N],Q[0][q*N])
 z=follow(P,Q[0][0],ONES)
 V=(4,5)+(0,)*p+(1,)+(0,)*r+(3,)+(2,)*m;U=(4,2)+V[2:]
 for s in(V,U):assert free(s);addorbit(P,s)
 swap(P,Q[1][I],V);swap(P,trans(orbit(V)[1],5),trans(orbit(U)[1],5))
 z=follow(P,Q[0][0],ONES);assert all(z[s]==star(2,5)for s in orbit(V))and all(z[s]==ONES for s in orbit(U));assert len(P)==8*K*N
 return P,z
if __name__=='__main__':
 from random import Random
 assert len(verify(0,0,1)[0])==240 # N=5 local base, excluded from combined family
 R=Random(123);count=0
 for N in(6,7,8,10,20,50):
  seen={}
  for _ in range(8):
   m=R.randrange(N-4);p=R.randrange(N-4-m);r=N-4-m-p
   if(p,r)==(0,1):continue
   P,z=verify(m,p,r);count+=1
   if(m,p,r)in seen:continue
   assert not any(set(P)&set(x)for x in seen.values());seen[m,p,r]=P
  print(N,len(seen),'distinct samples PASS',flush=True)
 print('total',count)
