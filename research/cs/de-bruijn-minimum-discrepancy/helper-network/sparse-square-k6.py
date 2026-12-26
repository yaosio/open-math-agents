"""Exact small certificate for K=6 sole-zero sparse core, all N>=5 by pumping.
No search or external dependencies. See large-alphabet-sparse-square.md.
"""
from collections import Counter
from itertools import product
K=6
ONES=(1,)*K
SWITCHES=((1,0,0,0),(1,0,1,0),(0,1,0,0),(0,0,0,0),(0,0,0,1),(0,1,0,1))
def F(w):return w[1:]+((w[0]+1)%K,)
def trans(w,q):return tuple((x+q)%K for x in w)
def orbit(w):
 Q=[w];s=F(w)
 while s!=w:Q.append(s);s=F(s)
 return Q
def rotate(z,q):return tuple(z[(h-q)%K]for h in range(K))
def star(e,d):return tuple(1+int(h==e)-int(h==d)for h in range(K))
def transfer(z,x,y):return tuple(z[h]+int(h==(x+1)%K)-int(h==(y+1)%K)for h in range(K))
def safe(w,z):
 H=[z[h]+w.count(h)for h in range(K)];N=len(w)
 return min(z)>=0 and sum(z)==K and max(H)<=N and all(l<=sum(H[(h+j)%K]for j in range(l))<=N+l for h in range(K)for l in range(2,K-1))
def free(w):return all(h in w or ((h-1)%K in w and (h+1)%K in w and w.index((h-1)%K)<len(w)-1-w[::-1].index((h+1)%K))for h in range(K))
def addorbit(p,w):
 Q=orbit(w);assert len(Q)==K*len(w);assert not set(Q)&set(p)
 p.update((s,F(s))for s in Q);return Q
def swap(p,x,y):assert x!=y and x[1:]==y[1:];p[x],p[y]=p[y],p[x]
def follow(p,s,z0):
 Z={};t=s;z=z0
 while t not in Z:
  Z[t]=z;v=p[t];assert t[1:]==v[:-1];z=tuple(z[h]+int(h==(t[0]+1)%K)-int(h==v[-1])for h in range(K));t=v
 assert t==s and z==z0;assert set(Z)==set(p);assert all(safe(s,z)for s,z in Z.items());return Z
def verify(N):
 assert N>=5;p={};Q=[]
 for u,v in product(range(2),repeat=2):Q.append(addorbit(p,(2,0,4 if u else 1,0 if v else 1)+(1,)*(N-4)))
 for q,(i0,i1,j0,j1)in enumerate(SWITCHES):
  for v,s in enumerate((i0,i1)):
   if s:swap(p,Q[v][q*N+2],Q[2+v][q*N+2])
  for u,s in enumerate((j0,j1)):
   if s:swap(p,Q[2*u][q*N+3],Q[2*u+1][q*N+3])
 z=follow(p,Q[0][0],ONES);assert z[Q[0][3*N]]==ONES
 # Join the prior two-head x/y gadget, one contact in each parity cycle.
 x=addorbit(p,(1,0)+(1,)*(N-2));y=addorbit(p,(3,0)+(1,)*(N-2))
 for q in range(K):swap(p,x[q*N],y[q*N])
 for q in (0,3):swap(p,x[q*N],Q[0][q*N])
 z=follow(p,Q[0][0],ONES)
 # Exit through a safe free star, then two free edits to uniform.
 V=(3,4,0)+(1,)*(N-4)+(3,);V1=(2,4,0)+(1,)*(N-4)+(3,);U=(2,4,0)+(1,)*(N-4)+(5,)
 for s in (V,V1,U):assert free(s);addorbit(p,s)
 swap(p,Q[3][1],V)
 swap(p,trans(V,2),trans(V1,2))
 swap(p,trans(orbit(V1)[N-1],1),trans(orbit(U)[N-1],1))
 z=follow(p,Q[0][0],ONES)
 assert z[V]==star(1,0)and z[V1]==star(1,5)and z[U]==ONES
 assert all(z[s]==star(1,0)for s in orbit(V))and all(z[s]==star(1,5)for s in orbit(V1))and all(z[s]==ONES for s in orbit(U))
 assert len(p)==9*K*N
 return len(p)
if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:]or range(5,31)):print(N,verify(N),'states PASS')
