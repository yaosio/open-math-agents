"""Exploratory exact-integer moment filter for conditional cap11, m<=5,
19/30 cross split with nonzero common XOR s (normalized whole A centroid).
No actual point set search."""
from math import comb
from itertools import product
from scipy.optimize import milp,Bounds,LinearConstraint
import numpy as np
T,B,E=19,30,58
def K(n,j,w):return sum((-1)**i*comb(w,i)*comb(n-w,j-i)for i in range(max(0,j-(n-w)),min(j,w)+1))
V=[(h,x,y,x*y)for h in (0,1)for x in range(-9,10,2)for y in range(-10,11,2)
   if x%4==(T-2*h)%4 and y%4==(B-2*h)%4 and abs(x)+abs(y)<=11]
nv=len(V);aux=['T0','Ts','B0','Bs','e0','es','mT','mB'];idx={k:nv+i for i,k in enumerate(aux)};N=nv+len(aux)
def row(fun,extra={}):
 r=[fun(*v)for v in V]+[0]*len(aux)
 for k,val in extra.items():r[idx[k]]=val
 return r
M=[];F=[]
for h in [0,1]:
 M.append(row(lambda hh,x,y,z:int(hh==h)));F.append(256-int(h==0))
 for name,L,f,m in [('T',T,lambda x,y,z:x,'mT'),('B',B,lambda x,y,z:y,'mB'),('e',E,lambda x,y,z:z,None)]:
  M.append(row(lambda hh,x,y,z: f(x,y,z) if hh==h else 0,{name+'0':-256,name+'s':-256*(-1)**h}));F.append(-L if h==0 else 0)
  if m:
   M.append(row(lambda hh,x,y,z:f(x,y,z)**2 if hh==h else 0,{m:-512*(-1)**h}));F.append(256*L-(L*L if h==0 else 0))
G=[];R=[]
G.append(row(lambda h,x,y,z:z*z));R.append(512*154-E*E)
G.append(row(lambda h,x,y,z:0,{'mT':1,'mB':1}));R.append(5)
for i,j,k,l in product(range(7),repeat=4):
 if i+j+k+l>6 or l>1:continue
 G.append(row(lambda h,x,y,z:-K(T,i,(T-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2)*((-1)**h if l else 1)))
 R.append(comb(T,i)*comb(B,j)*comb(E,k))
M=np.array(M,float);F=np.array(F,float);G=np.array(G,float);R=np.array(R,float)
ms=np.maximum(np.max(abs(M),axis=1),abs(F));ms[ms==0]=1
gs=np.maximum(np.max(abs(G),axis=1),abs(R));gs[gs==0]=1
lo=np.zeros(N);hi=np.full(N,np.inf)
for a in aux:hi[idx[a]]=1 if a[0]in 'TB' else 4 if a[0]=='e' else 5
res=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(lo,hi),
 constraints=[LinearConstraint(M/ms[:,None],F/ms,F/ms),LinearConstraint(G/gs[:,None],-np.inf,R/gs)],
 options={'time_limit':8})
print(res.message)
if res.x is not None:
 x=[int(round(v))for v in res.x]
 print(dict(zip(aux,x[nv:])),[(v,c)for v,c in zip(V,x)if c])
 print('eq',all(sum(int(a)*b for a,b in zip(r,x))==int(rhs)for r,rhs in zip(M,F)), 'ineq',all(sum(int(a)*b for a,b in zip(r,x))<=int(rhs)for r,rhs in zip(G,R)))
