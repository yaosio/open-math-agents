"""Aggregate all 21 punctures x90 three-dimensional slices. Exact local
profile witnesses are classified; LP is a numerical diagnostic, not a proof
unless a rational certificate is separately verified."""
import numpy as np
from itertools import combinations,product
from collections import Counter
from math import comb
from scipy.optimize import linprog
F=list(product(range(3),repeat=3));D=np.array([[sum(a!=b for a,b in zip(x,y)) for y in F] for x in F])
P=set()
for t in open('/tmp/a373-projected-dense3-all-csp.tsv'):
 k,m,r=map(int,t.split())
 if r!=10:continue
 I=[i for i in range(27) if m>>i&1];V=[D[i,j] for i,j in combinations(I,2)]
 P.add((k,V.count(1),V.count(2),V.count(3)))
P|={(0,0,0,0),(1,0,0,0),(2,1,0,0),(2,0,1,0),(2,0,0,1)}
P=sorted(P);n=5+len(P);assert all(sum(p[1:])==comb(p[0],2) for p in P)
# E3,...,E7, followed by number of instances of each exact profile in aggregate.
E=[];B=[];A=[];R=[]
def eq(a,b):E.append(a);B.append(b)
def le(a,b):A.append(a);R.append(b)
def vec():return np.zeros(n)
v=vec();v[:5]=1;eq(v,4950)
v=vec();v[5:]=1;eq(v,1890)
v=vec();v[5:]=[p[0] for p in P];eq(v,21000)
v=vec();v[0]=-18;v[5:]=[p[1] for p in P];eq(v,0)
v=vec();v[:2]=[-36,-18];v[5:]=[p[2] for p in P];eq(v,0)
v=vec();v[:3]=[-6,-12,-10];v[5:]=[p[3] for p in P];eq(v,0)
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
for k in range(1,8):
 v=vec();v[:5]=[-2*K(k,d) for d in range(3,8)];le(v,100*K(k,0))
for k in range(1,5):
 p=3**k;u,r=divmod(100,p);minsum=(p-r)*u*u+r*(u+1)**2;ell=p*minsum-10000
 v=vec();v[:5]=[-2*sum(C(7-j,k-j)*K(j,d) for j in range(1,k+1)) for d in range(3,8)]
 le(v,100*sum(C(7-j,k-j)*K(j,0) for j in range(1,k+1))-C(7,k)*ell)
bounds=[(769,1400)]+[(0,None)]*(n-1)
print('distinct profiles',len(P))
for j in range(5):
 v=vec();v[j]=1
 for sign in [1,-1]:
  r=linprog(sign*v,A_ub=A,b_ub=R,A_eq=E,b_eq=B,bounds=bounds,method='highs')
  print('E'+str(j+3),sign,r.status,None if not r.success else r.x[j],None if not r.success else list(r.x[:5]))
