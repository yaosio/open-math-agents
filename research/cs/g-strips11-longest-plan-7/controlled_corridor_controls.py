"""Random full-graph validation of controlled SCC corridor transfer and exact
local SAT relation witness for absence of an eligible corridor."""
from random import Random
from itertools import combinations
from collections import deque
from pysat.solvers import Solver
from pysat.formula import IDPool
r=Random(1877);checks=0;cases=0;satcases=0
def dist(G,s):
 D={s:0};Q=deque([s])
 while Q:
  u=Q.popleft()
  for v in G[u]:
   if v not in D:D[v]=D[u]+1;Q.append(v)
 return D
def graph(n,A):
 N=1<<n;G=[]
 for u in range(N):
  truth=sum(1<<(2*i+(u>>i&1))for i in range(n))
  G.append([u^(1<<i)for i in range(n)if A[2*i+1-(u>>i&1)]&truth])
 return G
def eligible(G,k):
 D=[dist(G,u)for u in range(1<<k)];good=set()
 for u in D[0]:
  C=set(v for v in D[u]if u in D[v])
  if all(any(v>>i&1 for v in C)and any(not(v>>i&1)for v in C)for i in range(k)):good.update(D[u])
 return good
for _ in range(200):
 n=7;A=[sum(1<<p for p in range(2*n)if p!=e and r.random()<.25)for e in range(2*n)];H=graph(n,A)
 S=tuple(r.sample(range(n),r.choice([2,3])));k=len(S)
 a=[]
 for i in range(k):
  for s in (0,1):
   e=2*S[i]+s;a.append(sum(1<<(2*j+sign)for j in range(k)for sign in (0,1)if A[e]>>(2*S[j]+sign)&1))
 G=graph(k,a);C=eligible(G,k)
 if C:
  cases+=1
  for v,d in dist(H,0).items():
   g=sum((v>>j&1)<<i for i,j in enumerate(S))
   if g in C:assert d<=50;checks+=1
 # Independent relational SAT encoding under pinned graph.
 for g in range(1<<k):
  V=IDPool();N=1<<k;R=[[V.id((u,v))for v in range(N)]for u in range(N)]
  F=[[R[u][u]]for u in range(N)]
  for u,row in enumerate(G):
   for v in row:F.append([R[u][v]])
  for u in range(N):
   for v in range(N):
    for w in range(N):F.append([-R[u][v],-R[v][w],R[u][w]])
  for u in range(N):
   Q=[]
   for i in range(k):
    Z=[]
    for v in range(N):
     if (u^v)>>i&1:
      z=V.id();F.extend([[-z,R[u][v]],[-z,R[v][u]],[z,-R[u][v],-R[v][u]]]);Z.append(z)
    z=V.id()
    for t in Z:F.append([-t,z])
    F.append([-z]+Z);Q.append(-z)
   F.append([-R[0][u],-R[u][g]]+Q)
  with Solver(name='minisat22',bootstrap_with=F)as s:assert s.solve()==(g not in C)
  satcases+=1
print('PASS',cases,'actual corridor cases;',checks,'full reachable endpoint checks;',satcases,'local SAT equivalence controls')
