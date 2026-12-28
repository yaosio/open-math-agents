#!/usr/bin/env python3
"""Exploratory odd-S even-kernel disjoint-support moment bounds."""
import math,numpy as np
from scipy.optimize import linprog
from math import comb
from fractions import Fraction as F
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
terms=[(u,z,j) for u in range(0,5,2) for z in range(5-u) for j in range(5-u-z)]
sh=[(u,z,j) for u in range(5) for z in range(5-u) for j in range(5-u-z)]
for s in range(10,25,2):
 T=[]
 for a in range(0,s+1,2):
  for b in range((s-a)//2+1):
   b2=s-a-b
   for w in range(25-s):
    if (0<a+b+w<9) or (0<a+b2+w<9):continue
    if (a+b+w)%4==2 and (a+b2+w)%4==2:continue
    T.append((a,b,w))
 def col(t):
  a,b,w=t;b2=s-a-b
  return [sum(support(a,c,s,u,z)*K(j,w,24-s)-4096*((u,z,j)==(a,c,w)) for c in set([b,b2])) for u,z,j in terms]+[sum((a+c+w)%2 for c in set([b,b2]))]
 def sc(t):
  a,b,w=t;b2=s-a-b
  return [sum((-1)**(a+c+w)*support(a,c,s,u,z)*K(j,w,24-s) for c in set([b,b2])) for u,z,j in sh]
 def wtq(t):
  a,b,w=t;return sum((a+c+w)%4==2 for c in set([b,s-a-b]))
 fixed=col((0,0,0));fixed[-1]-=2048;sf=sc((0,0,0));T.remove((0,0,0));A=np.array([col(t) for t in T],dtype=np.int64).T;S=np.array([sc(t) for t in T],dtype=np.int64).T
 c=np.array([wtq(t) for t in T]);fc=wtq((0,0,0))
 r=linprog(-c,A_eq=A,b_eq=-np.array(fixed),A_ub=-S,b_ub=sf,bounds=(0,None),method='highs')
 if r.success:
  y=[F(-x).limit_denominator(100000) for x in r.eqlin.marginals];z=[F(-x).limit_denominator(100000) for x in r.ineqlin.marginals];den=math.lcm(*(v.denominator for v in y+z));Y=np.array([int(x*den) for x in y],dtype=object);Z=np.array([int(x*den) for x in z],dtype=object)
  print(s,round(-r.fun+fc,3),'cert',den,list(Y),{t:z for t,z in zip(sh,Z) if z},'min',min(Y@A-Z@S-den*c),'bound',-Y@fixed+Z@sf+den*fc,flush=True)
 else:print(s,'none',r.status)
