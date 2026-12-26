"""A49 t10 double-fibre quotient: affine-basis moment relaxation.
Conditional W abs <=11, which forces D10 affinely spans F2^9.
"""
from math import comb
from scipy.optimize import linprog
import numpy as np
N=49;t=10;L=54;s=29
V=[]
for k in range(1,6):
 X=10-2*k
 for W in range(1,12,2):
  z=N-4+2*L-(W*W-2*X*X)
  if z%4==0 and 0<=z//4<=L:
   V.append((k,W,z//4))
print(V)
Lset=[2,4,6,8,10]
def count(k,l):
 return sum(comb(l,i)*comb(10-l,k-i)for i in range(1,k+1,2)if i<=l and k-i<=10-l)//(2 if k==5 else 1)
M=[];b=[]
for k in range(1,6):
 M.append([int(j==k)for j,w,r in V]+[0]*5);b.append(comb(10,k)//(2 if k==5 else 1))
 M.append([r if j==k else 0 for j,w,r in V]+[-count(k,l)for l in Lset]);b.append(0)
M.append([w*w for j,w,r in V]+[0]*5);b.append(512*(49+2*t)-49**2)
M.append([0]*len(V)+[1]*5);b.append(L)
r=linprog(np.zeros(len(V)+5),A_eq=np.array(M),b_eq=np.array(b),bounds=(0,None))
print(r.message)
if r.success:print('r_l',r.x[-5:])
