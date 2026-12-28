"""Test if a nonlex additive per-coordinate potential can orient actual
0 edges of the small preimage graphs and exact deeper rank counterexamples.
A diagnostic, not a proof of termination; LP infeasibility not certified."""
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import collections,time
def reach0(G):
 n=len(G);d=[0]*n
 for es in G:
  for v in es[0]:d[v]+=1
 Q=collections.deque(i for i,x in enumerate(d) if x==0);O=[]
 while Q:
  u=Q.popleft();O.append(u)
  for v in G[u][0]:
   d[v]-=1
   if d[v]==0:Q.append(v)
 assert len(O)==n
 R=[[{u},set(),set()] for u in range(n)]
 for u in reversed(O):
  for v in G[u][0]:
   for r in range(3):R[u][(r+1)%3]|=R[v][r]
 return R
def back(G):
 R=reach0(G);n=len(G);H=[[set() for _ in range(3)] for _ in range(n*3)]
 for u in range(n):
  for z in range(3):
   H[3*u+z][2].add(3*u+(z+1)%3)
   for b in (0,1):
    for v in R[u][(b-z)%3]:H[3*u+z][b].update(3*w for w in G[v][b+1])
 return H
def ds(u,k):
 s=[]
 for i in range(k):s.append(u%3);u//=3
 return s
def features(x,y,kind='digit'):
 if kind=='digit':
  for i,(a,b) in enumerate(zip(x,y)):
   if a!=b:
    if a:yield 2*i+a-1,1
    if b:yield 2*i+b-1,-1
 elif kind=='pair':
  for i,(a,b) in enumerate(zip(zip(x,x[1:]),zip(y,y[1:]))):
   if a!=b:
    yield 9*i+3*a[0]+a[1],1
    yield 9*i+3*b[0]+b[1],-1
def solve(E,k,kind):
 D=k*2 if kind=='digit' else (k-1)*9;X=[];Y=[];V=[]
 for i,(a,b) in enumerate(E):
  for j,v in features(a,b,kind):X.append(i);Y.append(j);V.append(v)
 A=sp.coo_matrix((V,(X,Y)),shape=(len(E),D)).tocsr()
 t=time.monotonic();r=linprog(np.zeros(D),A_ub=A,b_ub=-np.ones(len(E)),bounds=[(None,None)]*D,method='highs',options={'time_limit':10})
 print(kind,k,len(E),'status',r.status,'time',time.monotonic()-t,'max',max(abs(r.x)) if r.success else None,flush=True)
 if r.success and kind=='digit':print('weights',np.round(r.x.reshape(-1,2),5).tolist(),flush=True)
 return r
if __name__=='__main__':
 G=[[set(),set(),{0}]];E=[]
 for k in range(1,11):
  G=back(G)
  edges=[(ds(u,k),ds(v,k)) for u,e in enumerate(G) for v in e[0]]
  E.extend(edges)
  if k>=5:
   solve(E,k,'digit');solve(E,k,'pair')
 a='0010101211111112';b='0010110110110110';c='0010110100000000';d='0010101101000000'
 E.extend([(list(map(int,a)),list(map(int,b))),(list(map(int,c)),list(map(int,d)))])
 solve(E,16,'digit');solve(E,16,'pair')
