"""Necessary 3-block MacWilliams LP/MILP for A48 19/29 split, no |W|16."""
from hyperplane_split_lp import K
from math import comb
import numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from itertools import product
A,B,E=19,29,39
v=[(x,y,x*y) for x in range(1,A+1,2) for y in range(1,B+1,2) if x+y<=10 and x*y<=39]
# Add two complements synchronized with third block product sign: weights i,j,k survive iff i+k and j+k even.
eq=[[1]*len(v),[x*x for x,y,z in v],[y*y for x,y,z in v]]
rhs=[511,512*A-A*A,512*B-B*B]
ub=[[z*z for x,y,z in v]]
ur=[512*123-E*E]
# parity convolution: e odd support >=27, giving E2≤123.
for i,j,k in product(range(A+1),range(B+1),range(E+1)):
 if (i+k)%2 or (j+k)%2:continue
 row=[-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2) for x,y,z in v]
 c=comb(A,i)*comb(B,j)*comb(E,k)
 if (i,j,k) in ((2,0,0),(0,2,0)):eq.append(row);rhs.append(c)
 else:ub.append(row);ur.append(c)
M=np.array(eq,float);d=np.array(rhs,float);G=np.array(ub,float);h=np.array(ur,float)
ms=np.maximum(np.max(abs(M),axis=1),abs(d));gs=np.maximum(np.max(abs(G),axis=1),abs(h));ms[ms==0]=1;gs[gs==0]=1
r=linprog(np.zeros(len(v)),A_eq=M/ms[:,None],b_eq=d/ms,A_ub=G/gs[:,None],b_ub=h/gs,bounds=(0,None),method='highs')
print('types',len(v),'ineq',len(ub),'LP',r.status)
if r.success:
 m=milp(np.zeros(len(v)),integrality=np.ones(len(v)),bounds=Bounds(0,511),constraints=[LinearConstraint(M/ms[:,None],d/ms,d/ms),LinearConstraint(G/gs[:,None],-np.inf,h/gs)],options={'time_limit':8})
 print('MILP',m.status)
 if m.x is not None:
  z=[round(float(x)) for x in m.x]
  print('exact valid relaxation',all(sum(u*w for u,w in zip(row,z))==c for row,c in zip(eq,rhs)) and all(sum(u*w for u,w in zip(row,z))<=c for row,c in zip(ub,ur)),list(zip(v,z)))
