"""Exact affine-basis orbit constraints for cap13, t10, D full rank9.
LP exploration; any infeasibility must be certified exact."""
from math import comb
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
import numpy as np
from itertools import product
U=13;N=49;T=10;L=54
def C(n,k):return comb(n,k)if 0<=k<=n else 0
for h in (1,3,5,7,9):
 o=10-h
 # centroid as affine point (odd subset of D).
 R=[(i,j)for i in range(h+1)for j in range(o+1)if i+j>0 and (i+j)%2==0]
 S=[(i,j)for i in range(h+1)for j in range(o+1)if i+j>=3 and (i+j)%2]
 Cc=[];V=[]
 for a in range(h+1):
  for b in range(o+1):
   k=a+b
   if not 1<=k<=5:continue
   X=10-2*k
   n=C(h,a)*C(o,b)
   Zs=[]
   for W in range(-U,U+1,2):
    if W%4!=(49-2*(a%2))%4:continue
    z=N-4+2*L-W*W+2*X*X
    if z%4 or not 0<=z//4<=L:continue
    Zs.append((W,z//4))
   Cc.append((a,b,n,X,Zs))
   V.extend((a,b,w,j)for w,j in Zs)
 nv=len(V);nr=len(R);ns=len(S)
 def signs(a,b,i,j):
  return sum((-1)**(u+v)*C(i,u)*C(h-i,a-u)*C(j,v)*C(o-j,b-v) for u in range(i+1)for v in range(j+1))
 rows=[];rhs=[]
 for a,b,n,X,Zs in Cc:
  rows.append([int((aa,bb)==(a,b))for aa,bb,w,j in V]+[0]*(nr+ns));rhs.append(n)
  rows.append([j if (aa,bb)==(a,b)else 0 for aa,bb,w,j in V]+[-(n-signs(a,b,i,j))//2 for i,j in R]+[0]*ns);rhs.append(0)
  rows.append([w if (aa,bb)==(a,b)else 0 for aa,bb,w,j in V]+[0]*nr+[-signs(a,b,i,j)for i,j in S]);rhs.append(2*n*X)
 rows.append([0]*nv+[1]*nr+[0]*ns);rhs.append(L)
 rows.append([0]*(nv+nr)+[1]*ns);rhs.append(29)
 # centroid parity for S etc can be added later.
 lo=np.zeros(nv+nr+ns);hi=np.array([np.inf]*nv+[18*C(h,i)*C(o,j)for i,j in R]+[C(h,i)*C(o,j)for i,j in S],float)
 r=linprog(np.zeros(len(lo)),A_eq=np.array(rows,float),b_eq=np.array(rhs,float),bounds=list(zip(lo,hi)))
 print(h,'vars',len(lo),'LP',r.message,flush=True)
 if r.success:
  m=milp(np.zeros(len(lo)),integrality=np.ones(len(lo)),bounds=Bounds(lo,hi),constraints=[LinearConstraint(np.array(rows,float),np.array(rhs,float),np.array(rhs,float))],options={'time_limit':8.0})
  print(h,'MILP',m.message,flush=True)
  if m.x is not None:
   z=list(map(int,np.rint(m.x)));assert all(sum(a*b for a,b in zip(r,z))==b for r,b in zip(rows,rhs))
   print('witness',list(zip(R,z[nv:nv+nr])),list(zip(S,z[nv+nr:])),flush=True)
