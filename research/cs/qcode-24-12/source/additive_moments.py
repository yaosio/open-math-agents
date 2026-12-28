#!/usr/bin/env python3
"""Exploratory global weight-enumerator feasibility with new exact restrictions."""
from math import comb
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
def K(j,i,n=24):
    return sum((-1)**l*3**(j-l)*comb(i,l)*comb(n-i,j-l) for l in range(max(0,j-(n-i)),min(j,i)+1))
for mode in ('even','odd'):
 I=list(range(10,25,2)) if mode=='even' else list(range(9,25))
 J=list(range(1,25));d=len(I)+len(J)+25
 rows=[];lo=[];hi=[]
 def add(row,l,h):rows.append(row);lo.append(l);hi.append(h)
 a=np.zeros(d);a[:len(I)]=1;add(a,4095,4095)
 if mode=='odd':
  a=np.zeros(d);a[:len(I)]=[i%2 for i in I];add(a,2048,2048)
 for j in J:
  a=np.zeros(d);a[:len(I)]=[K(j,i) for i in I];a[len(I)+j-1]=-4096;add(a,-K(j,0),-K(j,0))
  if j in I:
   a=np.zeros(d);a[len(I)+j-1]=1;a[I.index(j)]=-1;add(a,0,np.inf)
 for j in range(25):
  a=np.zeros(d);a[:len(I)]=[(-1)**i*K(j,i) for i in I];a[len(I)+len(J)+j]=-4096;add(a,-K(j,0),-K(j,0))
 lower=np.zeros(d);upper=np.full(d,np.inf);upper[len(I):len(I)+4]=0
 r=milp(np.zeros(d),integrality=np.ones(d),bounds=Bounds(lower,upper),constraints=LinearConstraint(np.array(rows),np.array(lo),np.array(hi)),options={'time_limit':20})
 print(mode,r.status,r.message,flush=True)
 if r.x is not None:
  x=np.rint(r.x).astype('int64');A={0:1,**{i:int(x[z]) for z,i in enumerate(I)}};B={0:1,**{j:int(x[len(I)+j-1]) for j in J}};C={j:int(x[len(I)+len(J)+j]) for j in range(25)}
  ok=all(sum(A[i]*K(j,i) for i in A)==4096*B[j] and sum(A[i]*(-1)**i*K(j,i) for i in A)==4096*C[j] for j in range(25)) and all(B[j]>=A.get(j,0) for j in range(25)) and sum(A.values())==4096 and sum(A[i] for i in A if i%2)==(2048 if mode=='odd' else 0)
  print('integer replay',ok,'A',A,flush=True)
