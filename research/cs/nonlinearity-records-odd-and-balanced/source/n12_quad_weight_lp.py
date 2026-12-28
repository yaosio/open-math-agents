#!/usr/bin/env python3
"""Exploratory ordinary/signed Krawtchouk moment relaxation for 32 positive flips of quadratic bent."""
import math,numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
n=32
def K(j,w):return sum((-1)**i*math.comb(w,i)*math.comb(n-w,j-i) for i in range(max(0,j-(n-w)),min(j,w)+1))
for parity in [0,1]:
 for zero in [0,1]:
  labels=[(d,w) for d in (0,1) for w in range(n+1) if (not d and w<=18 or d and w>=14) and (parity or w%2==0) and not(d and w==0)]
  U=tuple(labels);m=len(U);J=8;N=m+2*J
  A=[];lo=[];hi=[]
  def add(r,l,h=None):A.append(r);lo.append(l);hi.append(l if h is None else h)
  for d,c in [(0,2080),(1,2016)]:r=[int(x[0]==d)for x in U]+[0]*(2*J);add(r,c)
  r=[int(x==(0,0))for x in U]+[0]*(2*J);add(r,1)
  if parity:r=[int(x[1]%2)for x in U]+[0]*(2*J);add(r,2048)
  for j in range(1,J+1):
   r=[K(j,w)for d,w in U]+[0]*(2*J);r[m+j-1]=-4096;add(r,0)
   # signed Krawtchouk moment = 64(choose(n,j)-2 negative subsets)
   r=[(-1)**d*K(j,w)for d,w in U]+[0]*(2*J);r[m+J+j-1]=128;add(r,64*math.comb(n,j))
  lb=[0]*N;ub=[4096]*m+[math.comb(n,j)for j in range(1,J+1)]*2
  lb[m]=ub[m]=zero;lb[m+1]=ub[m+1]=0;lb[m+J]=ub[m+J]=0
  r=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(lb,ub),constraints=LinearConstraint(np.array(A,dtype=float),lo,hi),options={'time_limit':3})
  print('parity',parity,'zero',zero,'status',r.status,r.message,flush=True)
  if r.x is not None:
   X=[round(v)for v in r.x];assert all(a<=sum(x*y for x,y in zip(row,X))<=b for row,a,b in zip(A,lo,hi));print('exact feasible relaxed spectrum',[(lab,v)for lab,v in zip(U,X)if v],flush=True)
