"""B18 centroid-zero/T31 normalized, no Fhat40/48: refined finite spectrum LP."""
from itertools import product
from math import comb
from scipy.optimize import linprog
import numpy as np
A,B,E=18,31,46
V=[]
for x in [-10,-6,-2,2,6,10]:
 for y in [-9,-5,-1,3,7,11]:
  if abs(x)+abs(y)>13:continue
  if abs(x*(y+1)) not in [0,8,16,24]:continue
  qb=((A-x)//4)%2;qt=((B-y)//4)%2
  V.append((x,y,x*y,qb,qt))
print('types',len(V),flush=True)
def K(n,k,w):return sum((-1)**j*comb(w,j)*comb(n-w,k-j) for j in range(max(0,k-(n-w)),min(k,w)+1))
G=[];h=[]
for i,j,k in product(range(A+1),range(B+1),range(E+1)):
 if i+j+k>5:continue
 G.append([-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2) for x,y,z,_,_ in V]);h.append(comb(A,i)*comb(B,j)*comb(E,k))
# B m≤7: sum m²≤7*C(18,2), but spectral b10 identity sharper; valid anyway.
G.append([x**4 for x,y,z,qb,qt in V]);h.append(512*(A*A+4*7*comb(A,2))-A**4)
G.append([z*z for x,y,z,qb,qt in V]);h.append(512*282-E*E)
# T/odd excess support s>=18 gives e² cap282 if max e9. exact partition independently.
G=np.array(G,float);h=np.array(h,float);gs=np.maximum(np.max(abs(G),axis=1),abs(h));gs[gs==0]=1
M=np.array([[1,x*x,y*y,x,y,qb,qt,qb^qt] for x,y,z,qb,qt in V],float).T
Q=[0,128,192,224,240,256,272,288,320,384]
feas=[];cnt=0
for qb,qt,qsum in product([128,192,224,240],Q[1:],Q):
 for a0,b0 in product([0,1],repeat=2):
  rhs=np.array([511,512*A-A*A,512*B-B*B,512*a0-A,512*b0-B,qb,qt,qsum],float)
  ms=np.maximum(np.max(abs(M),axis=1),abs(rhs));ms[ms==0]=1
  res=linprog(np.zeros(len(V)),A_eq=M/ms[:,None],b_eq=rhs/ms,A_ub=G/gs[:,None],b_ub=h/gs,bounds=(0,None),method='highs')
  cnt+=1
  if res.success:feas.append((qb,qt,qsum,a0,b0))
print('total',cnt,'feasible',len(feas),'qb weights',sorted({x[0] for x in feas}),'qt weights',sorted({x[1] for x in feas}),'qsum',sorted({x[2] for x in feas}))
print(feas[:30])
