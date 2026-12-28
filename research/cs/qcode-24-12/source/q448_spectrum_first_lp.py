#!/usr/bin/env python3
"""Spectral multiplicity relaxation for the five normalized Q448 profiles.
Continuous dual certificates independently checked in integer arithmetic."""
from q448_spectra import *
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from fractions import Fraction as F
from math import lcm
import numpy as np
N=32;triples=[(i,j,k) for i in range(len(W)) for j in range(i+1,len(W)) for k in range(j+1,len(W)) if (W[i][0]^W[j][0],W[i][1]^W[j][1])==W[k]]
def objective(T,v,p,zero):
 g=[4*x-32*zero for x in v]
 tw=sum((-1 if p>>i&1 else 1)*sum(g[j]*g[W.index((y[0]^t[0],y[1]^t[1]))] for j,y in enumerate(W) if (y[0]^t[0],y[1]^t[1]) in W) for i,t in enumerate(T))
 www=sum(6*g[i]*g[j]*g[k] for i,j,k in triples)
 return 24*tw+www
if __name__=='__main__':
 import sys
 for idx in ([int(sys.argv[1])] if len(sys.argv)>1 else range(len(cases))):
  T,offsets=cases[idx];P=sorted({sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets)) for h in range(N)})
  A=sorted(spectra(T,True));B={p:sorted(spectra(T,False,p)) for p in P};cnt=N//len(P);C=156-2*len(T);req=47616-144*448-2304*len(T)
  for a in A:
   assert sum(a)==C
   bs={p:[v for v in B[p] if all(abs(t)<=u and (t-u)%2==0 for t,u in zip(v,a))] for p in P}
   if any(not v for v in bs.values()):print(idx,a,'empty');continue
   opts=[(p,v) for p in P for v in bs[p]];d=len(opts);U=len(P);r=U.bit_length()-1;extra=14*U;pp={p:(p if U==4 else (p>>1 if U==2 else 0)) for p in P};assert set(pp.values())==set(range(U))
   rows=[];rhs=[]
   def add(f,b):rows.append([f(p,v) for p,v in opts]+[0]*extra);rhs.append(b)
   for p in P:add(lambda q,v:q==p,cnt-(p==0))
   for j in range(14):add(lambda p,v:v[j]**2,32*a[j]-a[j]**2)
   add(lambda p,v:objective(T,v,p,False),req*32-objective(T,a,0,True))
   for p in P:
    for j in range(14):
     rr=[v[j] if q==p else 0 for q,v in opts]+[0]*extra
     for z in range(U):rr[d+j*U+z]=-cnt*sg(pp[p],z)
     rows.append(rr);rhs.append(-a[j] if p==0 else 0)
   A2=np.array(rows,dtype=np.int64);b=np.array(rhs,dtype=np.int64)
   print('case',idx,'a',a,'vars',len(opts),'rows',len(b),flush=True)
   r=linprog(np.zeros(d+extra),A_eq=A2,b_eq=b,bounds=(0,None),method='highs')
   print('lp',r.status,r.message,flush=True)
   if r.status==2:
    m=len(b);z=linprog(np.ones(2*m),A_ub=np.vstack([np.hstack([-A2.T,A2.T]),np.hstack([b,-b])[None,:]]),b_ub=np.r_[np.zeros(len(opts)),-1],bounds=(0,None),method='highs')
    if z.success:
     y=z.x[:m]-z.x[m:];scale=min(abs(y[abs(y)>1e-10]));ys=[F(float(t/scale)).limit_denominator(100000) for t in y];D=lcm(*(q.denominator for q in ys));Y=np.array([int(q*D) for q in ys],dtype=object)
     print('certificate',list(Y),'min',min(Y@A2),'rhs',Y@b,flush=True)
   elif r.success:
    # Do not interpret floating infeasibility as proof; try integer multiplicities scoped.
    r2=milp(np.zeros(d+extra),integrality=np.ones(d+extra),bounds=Bounds(np.zeros(d+extra),np.r_[np.full(d,cnt),np.ones(extra)]),constraints=LinearConstraint(A2,b,b),options={'time_limit':12})
    print('milp',r2.status,r2.message,flush=True)
    if r2.x is not None:
     v=np.rint(r2.x).astype(int);print('exact replay',np.array_equal(A2@v,b),flush=True)
