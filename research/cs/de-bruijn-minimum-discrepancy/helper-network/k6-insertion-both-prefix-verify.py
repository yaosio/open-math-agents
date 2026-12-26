import runpy
from random import Random
from pathlib import Path
from itertools import product
D=runpy.run_path(str(Path(__file__).with_name('sparse-square-k6-sole0-disjoint.py')))
globals().update({k:v for k,v in D.items()if not k.startswith('__')and k!='verify'})
def check(T,m=0,n=0):
 assert T.count(1)>=2 and set(T)<={0,1};T=tuple(T);N=len(T)+3+m+n;p={};Q=[];I=1+m;J=I+1+n
 for u,v in product(range(2),repeat=2):Q.append(addorbit(p,(2,)+(1,)*m+(4 if u else 0,)+(0,)*n+(5 if v else 1,)+T))
 for q,(i0,i1,j0,j1)in enumerate(SWITCHES):
  for v,s in enumerate((i0,i1)):
   if s:swap(p,Q[v][q*N+I],Q[2+v][q*N+I])
  for u,s in enumerate((j0,j1)):
   if s:swap(p,Q[2*u][q*N+J],Q[2*u+1][q*N+J])
 z=follow(p,Q[0][0],ONES);assert z[Q[0][3*N]]==ONES
 x=addorbit(p,(1,)+(1,)*m+(0,)*(n+1)+(1,)+T);y=addorbit(p,(3,)+(1,)*m+(0,)*(n+1)+(1,)+T)
 for q in range(K):swap(p,x[q*N],y[q*N])
 for q in (0,3):swap(p,x[q*N],Q[0][q*N])
 z=follow(p,Q[0][0],ONES)
 i=T.index(1);T1=T[:i]+(4,)+T[i+1:]
 V=(3,)+(0,)*n+(5,)+T+(3,)+(2,)*m;V1=(3,)+(0,)*n+(5,)+T1+(3,)+(2,)*m;V2=(2,)+(0,)*n+(5,)+T1+(3,)+(2,)*m;U=(2,)+(0,)*n+(5,)+T1+(0,)+(2,)*m
 for s in (V,V1,V2,U):assert free(s);addorbit(p,s)
 swap(p,Q[1][I],V)
 swap(p,trans(orbit(V)[2+n+i],2),trans(orbit(V1)[2+n+i],2))
 swap(p,trans(V1,3),trans(V2,3))
 swap(p,trans(orbit(V2)[2+n+len(T)],2),trans(orbit(U)[2+n+len(T)],2))
 z=follow(p,Q[0][0],ONES)
 assert all(z[s]==star(3,4)for s in orbit(V))and all(z[s]==star(3,1)for s in orbit(V1))and all(z[s]==star(3,0)for s in orbit(V2))and all(z[s]==ONES for s in orbit(U));assert len(p)==10*K*N
 return p,z
if __name__=='__main__':
 R=Random(917);total=0
 for N in(5,6,7,10,20,50):
  seen={};count=0
  for _ in range(12):
   m=R.randrange(N-4);n=R.randrange(N-4-m);T=tuple(R.randrange(2)for _ in range(N-3-m-n));
   if T.count(1)<2:continue
   p,z=check(T,m,n);total+=1;count+=1;source=(m,n,T)
   if source in seen:continue
   assert not any(set(p)&set(v)for v in seen.values()),('cross-source collision',N,source)
   seen[source]=p
  print(N,'random unique',len(seen),'replays',count,'PASS',flush=True)
 print('total',total)
