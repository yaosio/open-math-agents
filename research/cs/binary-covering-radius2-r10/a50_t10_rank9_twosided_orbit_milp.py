"""Exploratory orbit relaxation. No floating infeasibility used as certificate."""
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
def K(n,k,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,k-i)for i in range(max(0,k-(n-w)),min(k,w)+1))
def build(a,v):
 bs=(a,10-a);types=list(product(range(a+1),range(11-a)));even=[x for x in types if sum(x)%2==0];odd=[x for x in types if sum(x)%2]
 mult=lambda x:comb(a,x[0])*comb(10-a,x[1]);S=[x for x in odd if sum(x)>1];R=[x for x in even if sum(x)>0]
 Q=(v*v-48)//2;M=(56+Q//2,47-Q//2,(30+v)//2,(30-v)//2)
 names=[];caps=[]
 def add(name,cap):names.append(name);caps.append(cap);return len(names)-1
 sv={x:[add(('S+',x),mult(x)),add(('S-',x),mult(x))]for x in S}
 rv={x:[(add(('R',x,u,t,d),mult(x)),u,t,d)for u in range(10-(sum(x)==2)) for t in range(10-(sum(x)==2)) for d in range(min(u,t)+2-(sum(x)==2))]for x in R}
 hv={}
 for x in types:
  k=sum(x);X=10-2*k;ga=x[0]%2
  L=set()
  if k in [0,10]:L.add(tuple(M[i] if k==0 or i<2 else -M[i] for i in range(4)))
  else:
   for W,G in product(range(-16,17,2),range(-v,v+1,2)):
    if W%4!=(0 if ga else 2)or G%4!=(0 if ga^(v%4==0) else 2):continue
    vals=(W*W+G*G-2*X*X-76,W*W-G*G-2*X*X-16)
    if any(h%4 for h in vals):continue
    z=(vals[0]//4,vals[1]//4,(W-2*X+G)//2,(W-2*X-G)//2)
    if any(abs(h)>m or (h-m)%2 for h,m in zip(z,M)):continue
    L.add(z)
  hv[x]=[(add(('H',x,z),mult(x)),z)for z in sorted(L)]
 rows=[];rhs=[]
 def eq(d,b):rows.append(d);rhs.append(b)
 for i in range(2):eq({V[i]:1 for V in sv.values()},M[i+2]);eq({V[0]:V[i+1] for y,L in rv.items()for V in L},M[i])
 for x,L in rv.items():eq({V[0]:1 for V in L},mult(x))
 for x,L in hv.items():
  eq({i:1 for i,z in L},mult(x))
  coeff=lambda y:K(a,x[0],y[0])*K(10-a,x[1],y[1])
  for j in range(4):
   row=({i:coeff(y)*V[j] for y,VV in rv.items() for i,*V in VV} if j<2 else {V[j-2]:coeff(y) for y,V in sv.items()})
   row.update({i:-z[j] for i,z in L});eq(row,0)
 # disjointness enforced by per-orbit slack
 for x,V in sv.items():eq({V[0]:1,V[1]:1,add(('unselected',x),mult(x)):1},mult(x))
 for j in range(2,4):eq({i:z[j]**2 for L in hv.values()for i,z in L},1024*M[j])
 eq({i:z[2]*z[3] for L in hv.values()for i,z in L},0)
 for j,k in [(0,0),(0,1),(1,1)]:
  row={i:z[j]*z[k] for L in hv.values()for i,z in L};row.update({i:-1024*V[j]*V[k] for L in rv.values()for i,*V in L});eq(row,0)
 for y in R:
  dd=int(sum(y)==2)
  row={i:d for i,u,t,d in rv[y]}
  for j in range(2):
   for delta in [-1,1]:
    x=list(y);x[j]+=delta;x=tuple(x)
    if x not in sv:continue
    c=x[j] if delta==1 else bs[j]-x[j]
    for i in sv[x]:row[i]=row.get(i,0)-c
  eq(row,0)
  # Inverse transform of square gives twice unordered same-sign pairs.
  for j in [0,1]:
   row={i:((z[2]**2+z[3]**2) if j==0 else 2*z[2]*z[3])*K(a,y[0],x[0])*K(10-a,y[1],x[1]) for x,L in hv.items()for i,z in L}
   row.update({i:-2048*(t if j else u)+2048*d for i,u,t,d in rv[y]})
   eq(row,2048*(1-dd)*mult(y))
 # DS collision count: 4 times all sign pair counts at distance2
 row={i:d*(d-1)for y,L in rv.items()for i,u,t,d in L}
 for y in R:
  if sum(y)==2:
   for i,u,t,d in rv[y]:row[i]=row.get(i,0)-4*(u+t-2*d)
 eq(row,0)
 E=lil_matrix((len(rows),len(names)),dtype='float64')
 for j,d in enumerate(rows):
  for i,c in d.items():E[j,i]=c
 return E.tocsr(),np.array(rhs),caps,names
if __name__=='__main__':
 for v in [8,10]:
  for a in range(0,11,2):
   E,b,caps,names=build(a,v);sc=np.maximum(1,np.asarray(abs(E).max(axis=1).toarray()).ravel());L=E.multiply((1/sc)[:,None]).tocsr();B=b/sc
   l=linprog(np.zeros(len(caps)),A_eq=L,b_eq=B,bounds=list(zip(np.zeros(len(caps)),caps)),method='highs')
   if not l.success:print(v,a,'LP',l.status,flush=True);continue
   m=milp(np.zeros(len(caps)),integrality=np.ones(len(caps)),bounds=Bounds(0,caps),constraints=[LinearConstraint(L,B,B)],options={'time_limit':5})
   if m.x is None:print(v,a,'MILP',m.status,flush=True)
   else:
    x=np.rint(m.x).astype(int);print(v,a,'integer',np.all(E@x==b),flush=True)
