"""Exact rational fractional clique upper per disjoint projected slice; aggregate to global branch."""
from unique38_lift import *
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from fractions import Fraction as Q
import numpy as np,json,time
U=[(s,)+w for s in (1,2) for w in V]
def estimate(A):
 n=len(A);P=np.array(A);D=np.count_nonzero(P[:,None]!=P[None,:],axis=2);adj=[sum(1<<j for j in np.flatnonzero((D[i]<3)&(D[i]>0)).tolist()) for i in range(n)];cl=[]
 def BK(R,P,X):
  if not(P|X):
   if len(R)>=2:cl.append(tuple(R))
   return
  Z=P|X;pv=-1;best=-1
  while Z:
   b=Z&-Z;Z-=b;j=b.bit_length()-1;k=(P&adj[j]).bit_count()
   if k>best:best=k;pv=j
  Q=P&~adj[pv]
  while Q:
   b=Q&-Q;Q-=b;j=b.bit_length()-1;BK(R+[j],P&adj[j],X&adj[j]);P-=b;X|=b
 BK([], (1<<n)-1,0)
 ii=[];jj=[]
 for i,q in enumerate(cl):
  for j in q:ii.append(i);jj.append(j)
 M=csr_matrix((np.ones(len(ii)),(ii,jj)),shape=(len(cl),n));r=linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(cl)),bounds=[(0,1)]*n,method='highs');assert r.success
 scale=1000000;y=[min(0,round(float(x)*scale)) for x in r.ineqlin.marginals];z=[0]*n
 for y0,q in zip(y,cl):
  for i in q:z[i]+=y0
 upper=[min(0,-scale-x) for x in z];assert all(a+b<=-scale for a,b in zip(z,upper));v=Q(-sum(y)-sum(upper),scale);return v
if __name__=='__main__':
 t=time.monotonic()
 for k in range(1,7):
  r=[estimate([w for w in U if w[k]==s]) for s in range(3)];print('coord',k,'bounds',r,'floors',[v.numerator//v.denominator for v in r],'sum',sum(v.numerator//v.denominator for v in r),'elapsed',time.monotonic()-t,flush=True)
