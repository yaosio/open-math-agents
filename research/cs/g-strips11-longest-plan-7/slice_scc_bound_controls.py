"""Independent directed all-pairs BFS/SCC quotient checks for random small slices."""
from random import Random
from collections import deque
r=Random(8191)
def dist(G):
 out=[]
 for s in range(len(G)):
  d={s:0};q=deque([s])
  while q:
   x=q.popleft()
   for y in G[x]:
    if y not in d:d[y]=d[x]+1;q.append(y)
  out.append(d)
 return out
def scc(G):
 D=dist(G);C=[];cid={};weights=[]
 for x in range(len(G)):
  if x in cid:continue
  z=set(y for y in D[x] if x in D[y]);weights.append(1+max(D[a][b] for a in z for b in z))
  for y in z:cid[y]=len(C)
  C.append(z)
 adj=[set() for c in C]
 for x,a in enumerate(G):
  for y in a:
   if cid[x]!=cid[y]:adj[cid[x]].add(cid[y])
 return C,cid,weights,adj
def bound(A,B):
 C,ca,wa,_=scc(A);D,cb,wb,_=scc(B)
 E,ce,_,adj=scc([x|y for x,y in zip(A,B)])
 w=[0]*len(E)
 for Z,v in zip(C,wa):w[ce[next(iter(Z))]]+=v
 for Z,v in zip(D,wb):w[ce[next(iter(Z))]]+=v
 seen={}
 def go(i):
  if i not in seen:seen[i]=w[i]+max((go(j) for j in adj[i]),default=0)
  return seen[i]
 return max(map(go,range(len(E))))-1, sum(wa)+sum(wb)-1
cnt=0;case=0
for n in (2,3,4,5):
 for _ in range(250):
  N=1<<(n-1);G=[]
  for layer in range(2):
   # independent random cube subgraphs, broader than guard-rule graphs
   G.append([{x^(1<<i) for i in range(n-1) if r.random()<.35} for x in range(N)])
  a,b=G;u,v=bound(a,b);assert u<=v
  # arbitrarily enable pivot cross edges
  full=[set(z) for z in a]+[{N+x for x in z} for z in b]
  for x in range(2*N):
   if r.random()<.4:full[x].add(x^N)
  for d in dist(full):
   for z in d.values():assert z<=u;cnt+=1
  case+=1
print('PASS',case,'random cube slice pairs;',cnt,'reachable independent distances')
