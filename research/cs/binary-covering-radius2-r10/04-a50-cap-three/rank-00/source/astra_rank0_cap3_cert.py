"""Reconstruct exact Farkas vectors for rank0 zero-centroid cap3 spectral cases."""
from astra_rank_bounds_cap16_rmweights import odd,rmweight
from math import comb,lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import json
def certificate(E,b):
 # Solve bounded dual to find ray; only accept exact integer recheck.
 E=np.array(E,dtype=np.int64);b=np.array(b,dtype=np.int64)
 scale=np.maximum(1,np.max(np.abs(E),axis=1));L=E/scale[:,None];B=b/scale
 p=linprog(B,A_ub=-L.T,b_ub=np.zeros(E.shape[1]),bounds=[(-1,1)]*len(b),method='highs')
 if not p.success or p.fun>=-1e-7:return None
 yy=p.x/scale
 for limit in [100,1000,10000,1000000]:
  f=[Fraction(float(x)).limit_denominator(limit)for x in yy];den=lcm(*(x.denominator for x in f)); y=[int(x*den)for x in f]
  col=[sum(y[i]*int(E[i,j])for i in range(len(y)))for j in range(E.shape[1])]
  rhs=sum(y[i]*int(b[i])for i in range(len(y)))
  if min(col)>=0 and rhs<0:return y,rhs
if __name__=="__main__":
 for D in range(2,102,3):
  for R,m,n1,n3,n5,n7,O2 in odd(-1,0,D,True):
   types=[]
   for j in range(n7+1):
    W=n7-2*j
    for A in (0,1):
     for e in (0,1,2):
      h=64*A+4*(1+W)-32*e
      if abs(h)>R or (R+h)%2 or not rmweight((R+h)//2,9,3) or not rmweight((R-h)//2,9,3):continue
      types.append((A,e,W,h))
   ranks=[2,3] if n7==3 else [1] if n7==1 else [0]
   for rank in ranks:
    cols=[]
    for A,e,W,h in types:
     cols.append([1,A,int(e==0),int(e==1),int(e==2),W,W*W,A*W,e*W,h,h*h])
    b=[1023,50-m,821+D,202-2*D,D,-n7,1024*n7-n7*n7,-14*n7-m*n7,74*n7,1024-R,1024*R-R*R]
    if n7==3:
     for j in range(4):
      for c,t in zip(cols,types):c.append(int(t[2]==3-2*j))
      b.append(((1<<(10-rank))*comb(3,j) if rank==3 or j%2==0 else 0)-int(j==0))
    cert=certificate(np.array(cols).T,b)
    print(D,R,n7,m,rank,cert,flush=True)
    if cert:json.dump({'D':D,'R':R,'n7':n7,'m':m,'rank':rank,'types':types,'y':cert[0],'rhs':cert[1],'b':b,'columns':cols},open(f'astra-rank0-cert-D{D}-R{R}-r{rank}.json','w'))
