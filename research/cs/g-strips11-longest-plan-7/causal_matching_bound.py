"""Causal-chain upper certificate with capacity of distinct state edges.
Each nonfinal flip injects into an essential transition. These transitions
have distinct source and target states on a shortest path. Permit positive
deficit for an action-edge potential inequality, charged to nonnegative
source/destination weights. Telescoping chains plus injectivity yields bound.
Rational verifier checks every inequality; SciPy merely proposes weights.
"""
import random
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from rank_sat import BASE,bfs
def essential(n,A,g):
 N=1<<n
 for u in range(N):
  if u==g:continue
  for j in range(n):
   v=u^(1<<j)
   if v==0:continue
   e=2*j+(v>>j&1)
   ps={p for p,ee in A if ee==e and(u>>(p//2)&1)==p%2}
   if len(ps)==1:
    p=next(iter(ps))
    if p//2!=j:yield u,v,p,e
def bound(n,A,g,matching=True):
 N=1<<n;off=3*n+1;K=off+N*(2 if matching else 1)
 edges=list(essential(n,A,g));nr=len(edges)+2*n;R=lil_matrix((nr,K));rhs=np.full(nr,-1.)
 sig=lambda l:1 if l%2 else -1
 for j,(u,v,p,e)in enumerate(edges):
  R[j,p]=-1;R[j,e]+=1;R[j,2*n+e//2]=sig(e);R[j,off+u]=-1
  if matching:R[j,off+N+v]=-1
 for l in range(2*n):
  j=len(edges)+l;R[j,l]=1;R[j,2*n+l//2]=sig(l);R[j,off-1]=-1
 c=np.zeros(K);c[off-1]=n;c[off:]=1
 for i in range(n):c[2*i+(g>>i&1)]-=1;c[2*n+i]-=g>>i&1
 bd=[(None,None)]*off+[(0,None)]*(K-off);bd[0]=(0,0)
 sol=linprog(c,A_ub=R.tocsr(),b_ub=rhs,bounds=bd,method='highs')
 if sol.status!=0:return None
 for den in (1,100,10000,1000000):
  z=[Fraction(float(x)).limit_denominator(den)for x in sol.x];h=z[:2*n];y=z[2*n:3*n];M=z[off-1];a=z[off:off+N];b=z[off+N:]if matching else[Fraction(0)]*N
  w=lambda e:1+sig(e)*y[e//2]
  if not all(v>=0 for v in a+b):continue
  if not all(M>=h[e]+w(e)for e in range(2*n)):continue
  if not all(h[p]-h[e]+a[u]+b[v]>=w(e)for u,v,p,e in edges):continue
  U=n*M-sum(h[2*i+(g>>i&1)]for i in range(n))-sum((g>>i&1)*y[i]for i in range(n))+sum(a)+sum(b)
  return U,len(edges)
 return None
if __name__=='__main__':
 d,g,_=bfs(7,BASE)
 print('paper exact distance',d[g],flush=True)
 for m in (False,True):print('matching' if m else 'source-only',bound(7,BASE,g,m),flush=True)
 rng=random.Random(22);n=7;A=[(p,e)for p in range(14)for e in range(14)if p!=e];ok=below=used=0
 for _ in range(80):
  a={x for x in A if rng.random()<rng.uniform(.03,.7)};d,g,p=bfs(7,a);r=bound(n,a,g)
  if r is None:continue
  ok+=1;below+=r[0]<51
  q=g;vs=set()
  while q:u,_,e=p[q];vs.add(e//2);q=u
  if len(vs)==n:assert r[0]>=d[g];used+=1
 print('rational certificates',ok,'/80','below51',below,'all-used BFS comparisons',used,flush=True)
