#!/usr/bin/env python3
"""Exploratory split LP for derivatives of the even stabilizer cubic."""
import math,numpy as np
from scipy.optimize import linprog
from math import comb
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
for s in range(10,25,2):
 T=[]
 for a in range(0,s+1,2):
  for b in range((s-a)//2+1):
   b2=s-a-b
   for w in range(25-s):
    if (a+b+w)%2 or (0<a+b+w<10) or (0<a+b2+w<10):continue
    T.append((a,b,w))
 def col(t):
  a,b,w=t;b2=s-a-b
  return [sum(support(a,c,s,u,z)*K(j,w,24-s)-4096*((u,z,j)==(a,c,w)) for c in set([b,b2])) for u,z,j in terms]
 def wtq(t):
  a,b,w=t;return sum((a+c+w)%4==2 for c in set([b,s-a-b]))
 def der(t):
  a,b,w=t;return len(set([b,s-a-b]))*((s-a-2*b)%4!=0)
 fixed=col((0,0,0));T.remove((0,0,0));A=np.array([col(t) for t in T],dtype=np.int64).T
 c=np.array([wtq(t) for t in T]);D=np.array([der(t) for t in T]);fc=wtq((0,0,0));fd=der((0,0,0))
 vals=[]
 for q in (512,768,896,960,992):
  A2=np.vstack([A,c]);b2=np.r_[-np.array(fixed),q-fc]
  f=linprog(D,A_eq=A2,b_eq=b2,bounds=(0,None),method='highs')
  g=linprog(-D,A_eq=A2,b_eq=b2,bounds=(0,None),method='highs')
  vals.append((q,round(f.fun+fd,3),round(-g.fun+fd,3)) if f.success and g.success else (q,'none'))
 print(s,vals,flush=True)
