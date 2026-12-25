import random,collections
from rank_sat import bfs,BASE
rng=random.Random(12);cases=0;subs=0;concats=0
def restrict(n,A,m,start,goal):
 d={start:0};q=collections.deque([start])
 while q:
  u=q.popleft()
  if u==goal:return d[u]
  for p,e in A:
   if m>>(e//2)&1 and (u>>(p//2)&1)==p%2:
    v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
    if v not in d:d[v]=d[u]+1;q.append(v)
 return None
for n in range(2,8):
 U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];N=1<<n
 for _ in range(100):
  A={a for a in U if rng.random()<rng.uniform(.01,.25)}
  d,g,_=bfs(n,A);cases+=1
  for S in range(1,N-1):
   if any(S>>(p//2)&1 and not(S>>(e//2)&1)for p,e in A):continue
   subs+=1
   dc=restrict(n,A,(N-1)^S,0,g&~S)
   assert dc is not None
   for ctx in {0,g&~S}:
    ds=restrict(n,A,S,ctx,ctx|g&S)
    if ds is not None:assert d[g]<=dc+ds;concats+=1
print('validated',cases,'tasks',subs,'independent sink subsets',concats,'endpoint concatenations')
