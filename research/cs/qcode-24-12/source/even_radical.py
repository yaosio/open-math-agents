#!/usr/bin/env python3
"""Try excluding invariant directions of wt/2 mod2 via split MacWilliams."""
import math,numpy as np
from scipy.optimize import linprog
from math import comb
def K(j,i,n):
 return sum((-1)**h*3**(j-h)*comb(i,h)*comb(n-i,j-h) for h in range(max(0,j-n+i),min(j,i)+1))
def support(a,b,s,u,z):
 # u even or odd arbitrary; a nonzero X/Y coordinates
 ret=0
 for i in range(max(0,u-b),min(s-a-b,u)+1):
  j=u-i
  for k in range(max(0,z-(s-a-u)),min(a,z)+1):
   zz=z-k
   if zz>s-a-u:continue
   ret+=comb(s-a-b,i)*comb(b,j)*2**u*(-1)**(j+k)*comb(a,k)*comb(s-a-u,zz)
 return ret
terms=[(u,z,j) for u in range(0,5,2) for z in range(5-u) for j in range(5-u-z)]
for s in (12,16,20,24):
 T=[]
 for a in range(0,s+1,2):
  for b in range((s-a)//2+1):
   b2=s-a-b
   if (s-a-2*b)%4:continue
   for w in range(25-s):
    if (a+b+w)%2 or (0<a+b+w<10) or (0<a+b2+w<10):continue
    T.append((a,b,w))
 def col(t):
  a,b,w=t;b2=s-a-b
  return [sum(support(a,c,s,u,z)*K(j,w,24-s)-4096*((u,z,j)==(a,c,w)) for c in set([b,b2])) for u,z,j in terms]
 fixed=col((0,0,0));T.remove((0,0,0));A=np.array([col(t) for t in T],dtype=np.int64).T
 r=linprog(np.zeros(len(T)),A_eq=A,b_eq=-np.array(fixed),bounds=(0,None),method='highs')
 print(s,len(T),r.status,r.message,flush=True)
 if r.status==2:
  # find integer-ish Farkas: y·A>=0, y·fixed>=1, minimize L1
  m=len(fixed);z=linprog(np.ones(2*m),A_ub=np.vstack([np.hstack([-A.T,A.T]),np.hstack([-np.array(fixed),np.array(fixed)])[None,:]]),b_ub=np.r_[np.zeros(len(T)),-1],bounds=(0,None),method='highs')
  print('dual',z.status,flush=True)
  if z.x is not None:
   from fractions import Fraction
   y=z.x[:m]-z.x[m:]
   # scale to integer with ratio to smallest nonzero, then lcm
   v=[Fraction(float(x/min(abs(y[abs(y)>1e-12])))).limit_denominator(100000) for x in y]
   d=math.lcm(*(x.denominator for x in v));Y=np.array([int(x*d) for x in v],dtype=object)
   print('cert',list(Y),'min',min(Y@A),'fixed',Y@fixed,flush=True)
