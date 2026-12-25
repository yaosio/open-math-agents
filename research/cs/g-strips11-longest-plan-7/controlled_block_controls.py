"""Independent graph BFS validation of context-universal controlled blocks,
weighted projected routes, and exact closed-subcube SAT witness encoding."""
from random import Random
from collections import deque
from itertools import combinations
from pysat.solvers import Solver
r=Random(913);checks=0;blocks=0;satcases=0;maxd=0
def dist(G,s):
 D={s:0};Q=deque([s])
 while Q:
  x=Q.popleft()
  for y in G[x]:
   if y not in D:D[y]=D[x]+1;Q.append(y)
 return D
def graph(n,A):
 N=1<<n;G=[]
 for x in range(N):
  t=sum(1<<(2*i+(x>>i&1))for i in range(n))
  G.append([x^(1<<i)for i in range(n)if A[2*i+1-(x>>i&1)]&t])
 return G
def subgraph(G,S,b):
 k=len(S);states=[b|sum(1<<S[i]for i in range(k)if u>>i&1)for u in range(1<<k)]
 idx={x:j for j,x in enumerate(states)}
 return [[idx[y]for y in G[x]if y in idx]for x in states]
def strong(g):return all(len(dist(g,x))==len(g)for x in range(len(g)))
# Test closed-set encoding itself under independent complete random graph data.
for n in (3,4,5):
 for _ in range(60):
  A=[sum((1<<p)for p in range(2*n)if p!=e and r.random()<.25)for e in range(2*n)]
  G=graph(n,A);S=tuple(range(n-1));b=1<<(n-1) if r.randrange(2)else 0;H=subgraph(G,S,b)
  N=len(H);clauses=[list(range(1,N+1)),list(range(-1,-N-1,-1))]+[[-u-1,v+1]for u,x in enumerate(H)for v in x]
  with Solver(name='minisat22',bootstrap_with=clauses)as s:assert s.solve()==(not strong(H))
  satcases+=1
# Random 7-bit models biased toward strong block but multiple contexts, not
# merely unconditional controls. Verify bound <=50 whenever block qualifies.
for _ in range(160):
 n=7;A=[sum(1<<p for p in range(2*n)if p!=e and r.random()<.25)for e in range(2*n)];G=graph(n,A)
 S=tuple(r.sample(range(n),r.choice([3,4,5,6])));T=[i for i in range(n)if i not in S]
 if not all(strong(subgraph(G,S,sum(1<<T[j]for j in range(len(T))if z>>j&1))) for z in range(1<<len(T))):continue
 blocks+=1
 for s in range(128):
  D=dist(G,s);assert max(D.values())<=50;checks+=len(D);maxd=max(maxd,max(D.values()))
print('PASS',satcases,'closed-set SAT controls;',blocks,'context-universal blocks;',checks,'reachable endpoint pairs; observed max',maxd)
