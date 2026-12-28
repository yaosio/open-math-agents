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
  T,offsets=cases[idx];P=sorted({sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets)) for h in range(32)});n=32//len(P)
  A=sorted(spectra(T,True));B={p:sorted(spectra(T,False,p)) for p in P};C=156-2*len(T);req=47616-144*448-2304*len(T)
  U=sorted({0,*offsets,*[x^y for x in offsets for y in offsets]});assert len(U)==len(P)
  for a in A:
   bs={p:[v for v in B[p] if all(abs(t)<=u and (t-u)%2==0 for t,u in zip(v,a)) and len({((u-t)//2)%2 for u,t in zip(a,v)})==1] for p in P}
   opts=[(p,v) for p in P for v in bs[p]]
   if any(not v for v in bs.values()):print(idx,a,'empty');continue
   for r in U+[-1]:
    rows=[];rhs=[]
    def add(f,b):rows.append([f(p,v) for p,v in opts]);rhs.append(b)
    for p in P:
     add(lambda q,v:q==p,n-(p==0))
     if r==-1:cnt=n//2
     else:
      hh=next(h for h in range(32) if sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets))==p)
      cnt=(n-(p==0))*(sg(hh,r)==-1)
     add(lambda q,v:q==p and ((a[0]-v[0])//2)%2==1,cnt)
    for j in range(14):add(lambda p,v:v[j]**2,32*a[j]-a[j]**2)
    add(lambda p,v:objective(T,v,p,False),req*32-objective(T,a,0,True))
    AA=np.array(rows,dtype=np.int64);b=np.array(rhs,dtype=np.int64)
    z=linprog(np.zeros(len(opts)),A_eq=AA,b_eq=b,bounds=(0,None),method='highs')
    print('case',idx,'a',a,'xor',r,'vars',len(opts),'lp',z.status,flush=True)
    if z.status==2:
     m=len(b);zz=linprog(np.ones(2*m),A_ub=np.vstack([np.hstack([-AA.T,AA.T]),np.hstack([b,-b])[None,:]]),b_ub=np.r_[np.zeros(len(opts)),-1],bounds=(0,None),method='highs')
     if zz.success:
      y=zz.x[:m]-zz.x[m:];scale=min(abs(y[abs(y)>1e-10]));v=[F(float(x/scale)).limit_denominator(100000) for x in y];D=lcm(*(x.denominator for x in v));Y=np.array([int(x*D) for x in v],dtype=object)
      print('certificate',list(Y),'min',min(Y@AA),'rhs',Y@b,flush=True)
