"""Independent BFS test: comparable slices have a shortest path with at most 2 pivot flips."""
from collections import deque
from random import Random
r=Random(4132);checks=0;strict=0
for n in (2,3,4,5):
 for _ in range(250):
  N=1<<n;pv=1<<(n-1);m=n-1
  A=[set() for _ in range(2*n)]
  for e in range(2*m):
   A[e]={g for g in range(2*m) if g!=e and r.random()<0.16}
  for e in range(2*m,2*n):
   A[e]={g for g in range(2*n) if g!=e and r.random()<0.16}
  # Add a subset of unconditional effects to weaker 0 slice, then
  # all those effects and some more to stronger 1 slice.
  for e in range(2*m):
   z=r.random()
   if z<.25:A[e].update((2*m,2*m+1))
   elif z<.5:A[e].add(2*m+1)
  G=[]
  for s in range(N):
   G.append([s^(1<<i) for i in range(n) if any((s>>(g//2)&1)==g%2 for g in A[2*i+1-(s>>i&1)])])
  for s in range(N):
   D={s:0};Q=deque([s])
   while Q:
    x=Q.popleft()
    for y in G[x]:
     if y not in D:D[y]=D[x]+1;Q.append(y)
   H={(s,0):0};Q=deque([(s,0)])
   while Q:
    x,k=Q.popleft()
    for y in G[x]:
     k2=k+bool((x^y)&pv)
     if k2<=2 and (y,k2) not in H:H[(y,k2)]=H[(x,k)]+1;Q.append((y,k2))
   for t,d in D.items():
    lim=1 if ((s^t)&pv) else (0 if s&pv else 2)
    assert d==min(H.get((t,k),999) for k in range(lim+1)), (n,s,t,d)
    checks+=1
print('PASS',checks,'reachable endpoint pairs across 1000 generated comparable slice graphs')
