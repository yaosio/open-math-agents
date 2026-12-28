#!/usr/bin/env python3
"""Refined split LP conditioned on an even stabilizer word and q0 derivative.
Numerical exploration; exact dual coefficients only if verified."""
import math,numpy as np
from math import comb
from scipy.optimize import linprog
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
def setup(s,Q,TT):
 T=[];minodd=15 if Q+16*TT==496 else 13
 for a in range(0,s+1,2):
  for b in range((s-a)//2+1):
   b2=s-a-b
   for w in range(25-s):
    ws=[a+c+w for c in set([b,b2])]
    if any((v%2 and v<minodd) or (v%2==0 and 0<v<12) for v in ws):continue
    if Q+16*TT==496 and 23 in ws:continue
    T.append((a,b,w))
 def col(t):
  a,b,w=t;b2=s-a-b;cs=set([b,b2]);ws=[a+c+w for c in cs]
  c=[sum(support(a,z0,s,u,z)*K(j,w,24-s)-4096*((u,z,j)==(a,z0,w)) for z0 in cs) for u,z,j in terms]
  c+=[sum(v%2 for v in ws),sum(v%4==2 for v in ws),sum(v in (12,24) for v in ws)]
  c+=[sum((-1)**v*K(j,v,24) for v in ws) for j in (1,2)]
  c+=[len(ws)*(ws[0]%2==0 and ((s-a-2*b)%4!=0))]
  return c
 def sc(t):
  a,b,w=t;b2=s-a-b
  return [sum((-1)**(a+c+w)*support(a,c,s,u,z)*K(j,w,24-s) for c in set([b,b2])) for u,z,j in sh]
 fixed=np.array(col((0,0,0)),dtype='int64');sf=np.array(sc((0,0,0)),dtype='int64');T.remove((0,0,0))
 A=np.array([col(t) for t in T],dtype='int64').T;S=np.array([sc(t) for t in T],dtype='int64').T
 rhs=np.r_[np.zeros(len(terms),dtype='int64'),2048,Q,TT,0,0,0]-fixed
 return A,S,rhs,sf,T
if __name__=='__main__':
 for Q,TT in ((384,6),(384,7),(448,2),(448,3)):
  for s in (12,14,16,18,20,22,24):
   A,S,b,sf,T=setup(s,Q,TT)
   vals=[]
   for der in (0,512,768):
    bb=b.copy();bb[-1]+=der
    r=linprog(np.zeros(len(T)),A_eq=A,b_eq=bb,A_ub=-S,b_ub=sf,bounds=(0,None),method='highs')
    vals.append((der,r.status))
   print(Q,TT,s,vals,flush=True)
