#!/usr/bin/env python3
"""Test linear-factor low-weight wt/2 Boolean polynomial case."""
import math,numpy as np
from math import comb
from scipy.optimize import linprog
def K(j,i,n):
 return sum((-1)**h*3**(j-h)*comb(i,h)*comb(n-i,j-h) for h in range(max(0,j-n+i),min(j,i)+1))
def support(a,b,s,u,z):
 ret=0
 for i in range(max(0,u-b),min(s-a-b,u)+1):
  j=u-i
  for k in range(max(0,z-(s-a-u)),min(a,z)+1):
   zz=z-k
   if zz>s-a-u:continue
   ret+=comb(s-a-b,i)*comb(b,j)*2**u*(-1)**(j+k)*comb(a,k)*comb(s-a-u,zz)
 return ret
terms=[(u,z,j) for u in range(5) for z in range(5-u) for j in range(5-u-z)]
for s in range(1,5):
 for parity in (0,1):
  T=[]
  for a in range(s+1):
   for b in range(s-a+1):
    for w in range(25-s):
     wt=a+b+w
     if wt%2 or (0<wt<10) or (a%2==parity and wt%4):continue
     T.append((a,b,w))
  def col(t):
   a,b,w=t
   return [support(a,b,s,u,z)*K(j,w,24-s)-4096*((u,z,j)==t) for u,z,j in terms]+[a%2]
  fixed=col((0,0,0));fixed[-1]-=2048
  T.remove((0,0,0));A=np.array([col(t) for t in T],dtype=np.int64).T
  r=linprog(np.zeros(len(T)),A_eq=A,b_eq=-np.array(fixed),bounds=(0,None),method='highs')
  print(s,parity,len(T),r.status,flush=True)
  if r.status==0:
   C=np.array([(a+b+w)%4==2 for a,b,w in T],dtype=int);r=linprog(-C,A_eq=A,b_eq=-np.array(fixed),bounds=(0,None),method='highs')
   print('max',r.fun,flush=True)
  elif r.status==2:
   m=len(fixed);z=linprog(np.ones(2*m),A_ub=np.vstack([np.hstack([-A.T,A.T]),np.hstack([-np.array(fixed),np.array(fixed)])[None,:]]),b_ub=np.r_[np.zeros(len(T)),-1],bounds=(0,None),method='highs')
   if z.x is not None:
    from fractions import Fraction
    y=z.x[:m]-z.x[m:];scale=min(abs(y[abs(y)>1e-12]));v=[Fraction(float(x/scale)).limit_denominator(10000) for x in y];d=math.lcm(*(x.denominator for x in v));Y=np.array([int(x*d) for x in v],dtype=object)
    print('cert',list(Y),'min',min(Y@A),'fixed',Y@fixed,flush=True)
