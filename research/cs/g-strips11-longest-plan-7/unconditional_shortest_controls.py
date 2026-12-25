"""Every shortest path uses at most n unconditional directions:
each completed coordinate excursion needs a distinct conditional witness."""
from random import Random
from collections import deque
r=Random(512);cases=0;checks=0;edges=0;maxh=0
for n in range(2,8):
 for _ in range(100):
  N=1<<n;A=[0]*(2*n);U=set()
  for e in range(2*n):
   z=r.random()
   if z<.25:A[e]=1<<(e^1);U.add(e)
   else:
    for j in range(n):
     if j!=e//2 and r.random()<.45:A[e]|=1<<(2*j+r.randrange(2))
  G=[]
  for x in range(N):
   t=sum(1<<(2*i+(x>>i&1))for i in range(n));G.append([(x^(1<<i),2*i+1-(x>>i&1))for i in range(n)if A[2*i+1-(x>>i&1)]&t])
  for s in range(N):
   D={s:0};H={s:0};Q=deque([s])
   while Q:
    u=Q.popleft()
    for v,e in G[u]:
     if v not in D:D[v]=D[u]+1;H[v]=-1;Q.append(v)
     if D[v]==D[u]+1:H[v]=max(H[v],H[u]+(e in U));edges+=1
   assert max(H.values())<=n
   maxh=max(maxh,max(H.values()));checks+=len(D)
  cases+=1
print('PASS',cases,'graphs;',checks,'reachable pairs;',edges,'shortest-DAG edges; max unconditional count',maxh)
