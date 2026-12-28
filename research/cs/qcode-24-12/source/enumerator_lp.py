#!/usr/bin/env python3
import math,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
def K(j,i,n=24):
    return sum((-1)**l*3**(j-l)*math.comb(i,l)*math.comb(n-i,j-l) for l in range(max(0,j-(n-i)),min(j,i)+1))
# variables a_i=A_i/3 for positive even i, B_j direct count/3 for positive j.
# A0=B0=1. MacWilliams exact integer equations.
for mind in (6,8,10,12):
  I=list(range(mind,25,2));J=list(range(1,25));d=len(I)+len(J)
  rows=[];lo=[];hi=[]
  a=np.zeros(d);a[:len(I)]=1;rows.append(a);lo.append(1365);hi.append(1365)
  for j in J:
    a=np.zeros(d);a[:len(I)]=[K(j,i) for i in I];a[len(I)+j-1]=-4096
    # 4096*B_j=K_j(0)+3 sum a_i*K_j(i), B_j=3 b_j
    rows.append(a);lo.append(-K(j,0)/3);hi.append(-K(j,0)/3)
    if j in I:
      a=np.zeros(d);a[len(I)+j-1]=1;a[I.index(j)]=-1;rows.append(a);lo.append(0);hi.append(np.inf)
  lower=np.zeros(d);upper=np.full(d,np.inf);upper[len(I):len(I)+4]=0
  c=np.zeros(d)
  if 8 in I:c[I.index(8)]=1
  r=milp(c,integrality=np.ones(d),bounds=Bounds(lower,upper),constraints=LinearConstraint(np.array(rows),np.array(lo),np.array(hi)),options={'time_limit':20})
  print('mind',mind,'status',r.status,r.message,flush=True)
  if r.x is not None:
    x=np.rint(r.x).astype('int64');A={0:1,**{i:int(3*x[z]) for z,i in enumerate(I)}};B={0:1,**{j:int(3*x[len(I)+j-1]) for j in J}}
    ok=all(sum(A[i]*K(j,i) for i in A)==4096*B[j] for j in range(25)) and all(B[j]>=A.get(j,0) for j in range(25)) and sum(A.values())==4096
    print('verified',ok,'A',A,flush=True)
