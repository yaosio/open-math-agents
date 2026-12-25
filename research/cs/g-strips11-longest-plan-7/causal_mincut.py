"""Discover stronger causal dual cuts by minimizing number of excluded action arcs.
Potential bounds are heuristic search restrictions, never a proof assumption:
every resulting certificate is checked exactly via causal_cuts.check.
"""
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
from fractions import Fraction
from causal_cuts import check
import sys,time,json,random
def run(n,L,g,sec,seed,B=20):
 rng=random.Random(seed);arcs=[(p,e)for p in range(2*n)for e in range(2*n)if p//2!=e//2];N=3*n+1;K=N+len(arcs);rows=len(arcs)+2*n+1
 A=lil_matrix((rows,K));ub=np.empty(rows);lo=np.full(rows,-np.inf)
 sig=lambda e:1 if e%2 else -1
 for j,(p,e)in enumerate(arcs):
  A[j,p]=-1;A[j,e]+=1;A[j,2*n+e//2]=sig(e);A[j,N+j]=-(3*B+1);ub[j]=-1
 for l in range(2*n):
  j=len(arcs)+l;A[j,l]=1;A[j,2*n+l//2]=sig(l);A[j,N-1]=-1;ub[j]=-1
 j=rows-1;A[j,N-1]=n
 for i in range(n):A[j,2*i+(g>>i&1)]-=1;A[j,2*n+i]-=g>>i&1
 ub[j]=L-1
 obj=np.zeros(K);obj[N:]=[rng.uniform(.8,1.2)for a in arcs]
 lower=np.array([-B]*N+[0]*len(arcs),float);upper=np.array([B]*N+[1]*len(arcs),float)
 lower[0]=upper[0]=0;lower[N-1]=-2*B;upper[N-1]=2*B+1
 z=np.zeros(K);z[N:]=1;t=time.monotonic()
 r=milp(obj,integrality=z,bounds=Bounds(lower,upper),constraints=LinearConstraint(A.tocsr(),lo,ub),options={'time_limit':sec})
 print('MILP status',r.status,'elapsed',time.monotonic()-t,'reported gap',getattr(r,'mip_gap',None),flush=True)
 if r.x is None:return None
 for m in (1,100,10000):
  vals=[Fraction(float(a)).limit_denominator(m)for a in r.x[:N]];h=vals[:2*n];y=vals[2*n:3*n];M=vals[-1]
  w=lambda l:1+sig(l)*y[l//2];bad=[(p,e)for p,e in arcs if h[p]-h[e]<w(e)]
  U=n*M-sum(h[2*i+(g>>i&1)]for i in range(n))-sum((g>>i&1)*y[i]for i in range(n))
  d={'cut':bad,'bound':str(U),'h':[str(x)for x in h],'y':[str(x)for x in y],'M':str(M)}
  try:check(n,L,g,d)
  except AssertionError:continue
  print('INDEPENDENT rational cut',len(bad),'bound',U,flush=True);return d
if __name__=='__main__':
 n,L,g,sec,seed=map(int,sys.argv[1:]);d=run(n,L,g,sec,seed)
 if d:json.dump(d,open(f'min-dual-cut-{n}-{g}-{seed}.json','w'))
