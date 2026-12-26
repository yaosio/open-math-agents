"""Exact finite replay of the three-edit unique-one U -> uniform H route.
All-order orbit separation and symbolic proof in k6-unique-one-qpair.md.
"""
from pathlib import Path
import runpy
D=runpy.run_path(str(Path(__file__).with_name('k6-unique-one-qpair.py')));G=runpy.run_path(str(Path(__file__).with_name('k6-insertion-both-prefix-verify.py')))
globals().update({k:v for k,v in D.items()if not k.startswith('__')and k not in ('verify','D','G')})
def verify_route(N):
 assert N>=6;p,z=D['verify'](N);U=(2,)+(0,)*(N-4)+(3,1,5)
 R1=(1,)+U[1:]
 if N==6:
  R2=(1,0,2,3,1,5);R3=(1,0,2,3,0,5);m,n,T=1,0,(1,1);ed=(0,2,4);gaps=(5,1)
 else:
  R2=(1,)+(0,)*(N-6)+(3,0,3,1,5);R3=(1,)+(0,)*(N-6)+(3,0,1,1,5);m,n,T=0,0,(0,0,1,1)+(0,)*(N-7);ed=(0,N-5,N-3);gaps=(5,2)
 P,Z=G['check'](T,m,n);assert not set(P)&set(p);p.update(P);z.update(Z)
 for w,g in zip((R1,R2),gaps):
  assert free(w);Q=addorbit(p,w);z.update((s,star(1,(1+g)%K))for s in Q)
 assert free(R3) and R3 in p and z[R3]==ONES
 for a,b,i in zip((U,R1,R2),(R1,R2,R3),ed):
  assert a[:i]==b[:i]and a[i+1:]==b[i+1:]and a[i]!=b[i]
  L=orbit(a)[i];R=orbit(b)[i];depth=next(d for d in range(K)if z[L]==star(1,d));q=(depth-(L[0]+1))%K;L,R=trans(L,q),trans(R,q)
  assert transfer(z[L],L[0],R[0])==z[R];swap(p,L,R)
 Z=follow(p,U,ONES);assert Z==z and len(p)==18*K*N
 return len(p)
if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:]or[6,7,8,9,10,30,100]):print(N,verify_route(N),'states PASS')
