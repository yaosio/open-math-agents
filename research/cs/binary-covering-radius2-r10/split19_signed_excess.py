from hyperplane_split_lp import K
from math import comb
import numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from itertools import product
A,B,E=19,29,39
v=[]
for p in range(1,20,2):
 for q in range(1,30,2):
  if p+q>10 or p*q>39:continue
  x=p if (p-A)%4==0 else -p
  y=q if (q-B)%4==0 else -q
  v.append((x,y,x*y))
print('types',len(v),flush=True)
ub=[];ur=[]
for i,j,k in product(range(A+1),range(B+1),range(E+1)):
 row=[-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2) for x,y,z in v]
 c=comb(A,i)*comb(B,j)*comb(E,k)
 ub.append(row);ur.append(c)
ub.append([z*z for x,y,z in v]);ur.append(512*123-E*E)
G=np.array(ub,float);h=np.array(ur,float)
gs=np.maximum(np.max(abs(G),axis=1),abs(h));gs[gs==0]=1
for a0,b0,e0 in product((0,1),(0,1),range(9)):
 # normalized origin may be in either fibre, but e(0) exactly multiplicity-1.
 eq=[[1]*len(v),[x*x for x,y,z in v],[y*y for x,y,z in v],
     [x for x,y,z in v],[y for x,y,z in v],[z for x,y,z in v]]
 rhs=[511,512*A-A*A,512*B-B*B,512*a0-A,512*b0-B,512*e0-E]
 M=np.array(eq,float);d=np.array(rhs,float);ms=np.maximum(np.max(abs(M),axis=1),abs(d));ms[ms==0]=1
 r=linprog(np.zeros(len(v)),A_eq=M/ms[:,None],b_eq=d/ms,A_ub=G/gs[:,None],b_ub=h/gs,bounds=(0,None),method='highs')
 if not r.success:print(a0,b0,e0,'LP infeasible' if r.status==2 else r.message,flush=True);continue
 m=milp(np.zeros(len(v)),integrality=np.ones(len(v)),bounds=Bounds(0,511),constraints=[LinearConstraint(M/ms[:,None],d/ms,d/ms),LinearConstraint(G/gs[:,None],-np.inf,h/gs)],options={'time_limit':2})
 if m.x is not None:
  z=[round(float(x)) for x in m.x]
  ok=all(sum(u*w for u,w in zip(row,z))==c for row,c in zip(eq,rhs)) and all(sum(u*w for u,w in zip(row,z))<=c for row,c in zip(ub,ur))
  print(a0,b0,e0,'exact valid relaxation',ok,list(zip(v,z)),flush=True)
 else:print(a0,b0,e0,'MILP',m.status,flush=True)
