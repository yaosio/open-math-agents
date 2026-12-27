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
def congruence_basis(rows, rhs, mod=512):
 # Each congruence row has last coordinate the RHS. Unit row operations preserve solution set.
 def val(x):return (x&-x).bit_length()-1 if x else 99
 R=list({tuple([*(int(x)%mod for x in row),int(c)%mod]) for row,c in zip(rows,rhs)})
 R=[list(x) for x in R];B=[]
 while R:
  cand=min(((val(x),j,i) for j,row in enumerate(R) for i,x in enumerate(row[:-1])),default=(99,0,0))
  vv,j,i=cand
  if vv==99:
   if any(row[-1] for row in R):return None
   break
  p=1<<vv;row=R.pop(j);inv=pow(row[i]//p,-1,mod//p);row=[(x*inv)%mod for x in row]
  B.append(row)
  R=[[(x-y*(other[i]//p))%mod for x,y in zip(other,row)] for other in R]
  R=[list(x) for x in set(map(tuple,R))]
 return B
ub=[];ur=[]
for i,j,k in product(range(A+1),range(B+1),range(E+1)):
 row=[-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2) for x,y,z in v]
 c=comb(A,i)*comb(B,j)*comb(E,k)
 ub.append(row);ur.append(c)
Cb=congruence_basis(ub,ur)
assert Cb is not None
print('modular row basis',len(Cb),flush=True)
ub.append([z*z for x,y,z in v]);ur.append(512*123-E*E)
G=np.array(ub,float);h=np.array(ur,float)
gs=np.maximum(np.max(abs(G),axis=1),abs(h));gs[gs==0]=1
for a0,b0,e0,x4 in product((0,1),(0,1),range(9),(0,128,192)):
 if x4==128 and e0+1>4 or x4==192 and e0!=0:continue
 # normalized origin may be in either fibre, but e(0) exactly multiplicity-1.
 eq=[[1]*len(v),[x*x for x,y,z in v],[y*y for x,y,z in v],
     [x for x,y,z in v],[y for x,y,z in v],[z for x,y,z in v],[int(abs(x+y)==4) for x,y,z in v]]
 rhs=[511,512*A-A*A,512*B-B*B,512*a0-A,512*b0-B,512*e0-E,x4]
 M=np.array(eq,float);d=np.array(rhs,float);ms=np.maximum(np.max(abs(M),axis=1),abs(d));ms[ms==0]=1
 r=linprog(np.zeros(len(v)),A_eq=M/ms[:,None],b_eq=d/ms,A_ub=G/gs[:,None],b_ub=h/gs,bounds=(0,None),method='highs')
 if not r.success:print(a0,b0,e0,x4,'LP infeasible' if r.status==2 else r.message,flush=True);continue
 k=len(Cb)
 C=np.array([row[:-1] for row in Cb],float);cc=np.array([row[-1] for row in Cb],float)
 MC=np.column_stack([M/ms[:,None],np.zeros((len(M),k))]);GC=np.column_stack([G/gs[:,None],np.zeros((len(G),k))]);C=np.column_stack([C,-512*np.eye(k)])
 m=milp(np.zeros(len(v)+k),integrality=np.ones(len(v)+k),bounds=Bounds(0,511),constraints=[LinearConstraint(MC,d/ms,d/ms),LinearConstraint(GC,-np.inf,h/gs),LinearConstraint(C,cc,cc)],options={'time_limit':3})
 if m.x is not None:
  z=[round(float(x)) for x in m.x[:len(v)]]
  ok=all(sum(u*w for u,w in zip(row,z))==c for row,c in zip(eq,rhs)) and all(sum(u*w for u,w in zip(row,z))<=c for row,c in zip(ub,ur))
  ok=ok and all((sum(u*w for u,w in zip(row,z))-c)%512==0 for row,c in zip(ub[:-1],ur[:-1]))
  print(a0,b0,e0,x4,'exact valid relaxation',ok,list(zip(v,z)),flush=True)
 else:print(a0,b0,e0,x4,'MILP',m.status,flush=True)
