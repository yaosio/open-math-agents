"""Threshold-specific causal matching dual: only L-n distinct essential causal
steps occur in an exact length-L shortest path using all n bits.
Charge each selected edge a common tau>=0 plus nonnegative per-source/target
penalties. Bound includes (L-n)*tau, not a sum over unused states.
A bound strictly below L rules out this exact target for the fixed graph/goal.
"""
import random
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from rank_sat import BASE,bfs
from causal_matching_bound import essential
def cert(n,A,g,L):
 N=1<<n;off=3*n+1;tauidx=off+2*N;K=tauidx+1
 E=list(essential(n,A,g));R=lil_matrix((len(E)+2*n,K));rhs=np.full(len(E)+2*n,-1.)
 sig=lambda l:1 if l%2 else -1
 for j,(u,v,p,e)in enumerate(E):
  R[j,p]=-1;R[j,e]+=1;R[j,2*n+e//2]=sig(e);R[j,off+u]=-1;R[j,off+N+v]=-1;R[j,tauidx]=-1
 for l in range(2*n):
  j=len(E)+l;R[j,l]=1;R[j,2*n+l//2]=sig(l);R[j,off-1]=-1
 c=np.zeros(K);c[off-1]=n;c[off:tauidx]=1;c[tauidx]=L-n
 for i in range(n):c[2*i+(g>>i&1)]-=1;c[2*n+i]-=g>>i&1
 bds=[(None,None)]*off+[(0,None)]*(K-off);bds[0]=(0,0)
 sol=linprog(c,A_ub=R.tocsr(),b_ub=rhs,bounds=bds,method='highs')
 if sol.status!=0:return None
 for den in (1,100,10000,1000000):
  z=[Fraction(float(x)).limit_denominator(den)for x in sol.x];h=z[:2*n];y=z[2*n:3*n];M=z[off-1];a=z[off:off+N];b=z[off+N:tauidx];tau=z[tauidx];w=lambda e:1+sig(e)*y[e//2]
  if tau<0 or not all(x>=0 for x in a+b):continue
  if not all(M>=h[e]+w(e)for e in range(2*n)):continue
  if not all(h[p]-h[e]+tau+a[u]+b[v]>=w(e)for u,v,p,e in E):continue
  U=n*M-sum(h[2*i+(g>>i&1)]for i in range(n))-sum((g>>i&1)*y[i]for i in range(n))+(L-n)*tau+sum(a)+sum(b)
  return U
 return None
if __name__=='__main__':
 d,g,p=bfs(7,BASE);print('known50 goal',g,'L50 upper',cert(7,BASE,g,50),'L52 upper',cert(7,BASE,g,52),flush=True)
 results=[]
 for v in range(1,128):
  if v.bit_count()%2==1:
   x=cert(7,BASE,v,51);results.append(x)
 print('paper all odd goals: certified <51',sum(x is not None and x<51 for x in results),'of',len(results),'values',sorted(set(x for x in results if x is not None)),flush=True)
 rng=random.Random(4);n=7;A=[(p,e)for p in range(14)for e in range(14)if p!=e]
 ok=below=0
 for _ in range(60):
  a={x for x in A if rng.random()<rng.uniform(.05,.6)};x=cert(n,a,7,51)
  if x is not None:ok+=1;below+=x<51
 print('random certs',ok,'excluded',below,flush=True)
