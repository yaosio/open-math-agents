"""Unrestricted size100 LP relaxation with mandatory five anchors, exact integer marginal
convexity and PSD anchor-kernel cuts. No claim of full feasibility if relaxation survives.
"""
from itertools import product,combinations
from collections import defaultdict
from math import comb
from fractions import Fraction as Q
import numpy as np,json,sys,time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from pathlib import Path
F=list(product(range(3),repeat=7));ix={w:i for i,w in enumerate(F)}
def d(a,b):return sum(x!=y for x,y in zip(a,b))
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
class LP:
 def __init__(self):self.bounds=[];self.A=[];self.B=[];self.E=[];self.F=[]
 def var(self,lo=0,hi=None):self.bounds.append((lo,hi));return len(self.bounds)-1
 def ub(self,a,b):self.A.append({i:v for i,v in a.items() if v});self.B.append(b)
 def eq(self,a,b):self.E.append({i:v for i,v in a.items() if v});self.F.append(b)
 def matrix(self,rows):
  ii=[];jj=[];vv=[]
  for i,r in enumerate(rows):
   for j,v in r.items():ii.append(i);jj.append(j);vv.append(v)
  return csr_matrix((vv,(ii,jj)),shape=(len(rows),len(self.bounds)),dtype=float)
 def solve(self,objective=None):
  n=len(self.bounds);c=np.zeros(n)
  if objective:
   for i,v in objective.items():c[i]=v
  return linprog(c,A_ub=self.matrix(self.A),b_ub=self.B,A_eq=self.matrix(self.E),b_eq=self.F,bounds=self.bounds,method='highs-ipm',options={'time_limit':20})
def build(i,no):
 J=json.load(open('/tmp/a373-five-anchor-patterns.json'));W=[tuple(w) for w in J[i]['words']];assert not(no and J[i]['triangle']);V=[w for w in F if w in W or all(d(w,a)>=3 for a in W)]
 if no:
  ban={tuple(3-x-y if x!=y else x for x,y in zip(a,b)) for a,b in combinations(W,2) if d(a,b)==3};V=[w for w in V if w not in ban]
 L=LP();X={w:L.var(1 if w in W else 0,1) for w in V};E={j:L.var(0,4950) for j in range(3,8)};L.eq({x:1 for x in X.values()},100);L.eq({x:1 for x in E.values()},4950)
 # mandatory shell degree and coordinate-max condition
 shell=[w for w in V if sum(x!=0 for x in w)==3];L.ub({X[w]:-1 for w in shell},-16);L.ub({X[w]:-1 for w in shell if w[0]},-7)
 for j in range(1,7):L.ub({X[w]:int(w[j]!=0)-int(w[0]!=0) for w in shell},0)
 # Radius-one packing.
 G=defaultdict(list)
 for w in V:
  G[w].append(X[w])
  for j in range(7):
   for v in range(3):
    if v!=w[j]:G[w[:j]+(v,)+w[j+1:]].append(X[w])
 for q in G.values():L.ub({x:1 for x in q},1)
 # Fourier exact lower bounds.
 for k in range(1,8):L.ub({E[j]:-2*K(k,j) for j in E},99*K(k,0))
 groups=[]
 for k in range(1,5):
  cap={1:38,2:18,3:6 if no else 9,4:2 if no else 3}[k];cells=[]
  for cc in combinations(range(7),k):
   G=defaultdict(list)
   for w in V:G[tuple(w[j] for j in cc)].append(X[w])
   for q in G.values():
    L.ub({x:1 for x in q},cap)
    if k==1:L.ub({x:-1 for x in q},-24)
    cells.append(q)
  groups.append(cells)
  L.ub({E[j]:2*C(7-j,k) for j in E},(cap-1)*100*C(7,k))
 L.ub({E[3]:-1},-769)
 L.groups=groups
 # Each fixed anchor's pair memberships enter E_i once for anchor-anchor and once for other.
 for j in E:
  q={X[w]:sum(d(a,w)==j for a in W) for w in V if w not in W}
  c=sum(d(a,b)==j for a,b in combinations(W,2))
  L.ub({**q,E[j]:-1},-c)
 return L,X,E,W,V
def cuts(L,X,E,W,V,sol):
 dist=np.array([[d(a,w) for w in V] for a in W]);ad=np.array([[d(a,b) for b in W] for a in W]);x=sol[:len(V)];n=0;mx=0
 for k in range(1,8):
  table=np.array([K(k,j) for j in range(8)]);G=table[ad];D=table[dist];z=D@x;S=100*K(k,0)+sum(2*K(k,j)*sol[E[j]] for j in E)
  f=np.linalg.lstsq(G.astype(float),z,rcond=1e-10)[0];scale=1000;f=np.round(f*scale).astype(np.int64)
  lhs=2*scale*float(f@z)-scale*scale*S;rhs=int(f@G@f);gap=(lhs-rhs)/scale**2;mx=max(mx,gap)
  if gap>1e-4:
   a={X[w]:int(v) for w,v in zip(V,2*scale*(f@D)) if v};a.update({E[j]:-2*scale*scale*K(k,j) for j in E})
   L.ub(a,scale*scale*100*K(k,0)+rhs);n+=1
 return n,mx
def marginal_cuts(L,X,E,V,sol):
 n=0;mx=0
 for k,groups in enumerate(L.groups,1):
  a=defaultdict(int);b=0
  for q in groups:
   t=int(sum(sol[i] for i in q)+1e-8);b+=t*(t+1)//2
   for i in q:a[i]+=t
  for j in E:a[E[j]]-=C(7-j,k)
  gap=sum(v*sol[i] for i,v in a.items())-b;mx=max(mx,gap)
  if gap>1e-5:L.ub(a,b);n+=1
 return n,mx
class FourierCuts:
 def __init__(self,V):
  chars=np.array(F,dtype=np.int16);words=np.array(V,dtype=np.int16);self.weight=np.count_nonzero(chars,axis=1);self.phase=(chars@words.T)%3;self.B=[(self.phase==v).astype(np.int16) for v in range(3)]
 def add(self,L,X,E,V,sol):
  x=sol[:len(V)];n=np.stack([b@x for b in self.B],axis=1);h=np.floor(n+1e-8).astype(np.int64);added=0;mx=0
  for k in range(1,8):
   mask=self.weight==k;hk=h[mask];cnt=int(mask.sum())
   c=np.zeros(len(V),np.int64)
   for t in range(3):c+=3*((2*hk[:,t]+1)@self.B[t][mask])
   rhs=int(3*np.sum(hk*(hk+1))+cnt*10000+2*100*K(k,0))
   a={X[w]:int(v) for w,v in zip(V,c) if v};a.update({E[j]:-4*K(k,j) for j in E})
   gap=sum(v*sol[i] for i,v in a.items())-rhs;mx=max(mx,gap)
   if gap>1e-5:L.ub(a,rhs);added+=1
  return added,mx
if __name__=='__main__':
 i,no,iters=map(int,sys.argv[1:]);L,X,E,W,V=build(i,bool(no));t=time.monotonic();FC=FourierCuts(V);print(i,no,'vars',len(L.bounds),'rows',len(L.A),len(L.E),flush=True)
 for j in range(iters):
  r=L.solve({E[3]:1})
  if not r.success:print('stop',j,r.status,r.message,flush=True);break
  n,gap=cuts(L,X,E,W,V,r.x);m,fg=FC.add(L,X,E,V,r.x);nn,mg=marginal_cuts(L,X,E,V,r.x);print(j,'E3 bound',r.fun,'new PSD cuts',n,'new integer Fourier cuts',m,'marginal cuts',nn,'max gap',gap,fg,mg,'elapsed',time.monotonic()-t,flush=True);n+=m+nn
  if not n:break
