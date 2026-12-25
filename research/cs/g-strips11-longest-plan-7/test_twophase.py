import random,collections
from rank_sat import bfs
rng=random.Random(19);cases=0;pairchecks=0;intersections=0
def reach(A,m,start,reverse=False):
 d={start:0};q=collections.deque([start])
 while q:
  u=q.popleft()
  for p,e in A:
   j=e//2
   if not(m>>j&1):continue
   if not reverse:
    if (u>>(p//2)&1)!=p%2:continue
    v=(u&~(1<<j))|((e%2)<<j)
   else:
    if (u>>j&1)!=e%2:continue
    v=u^(1<<j)
    if (v>>(p//2)&1)!=p%2:continue
   if v not in d:d[v]=d[u]+1;q.append(v)
 return d
for n in range(2,7):
 N=1<<n;U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
 for _ in range(40):
  A={a for a in U if rng.random()<rng.uniform(.01,.35)};d,g,_=bfs(n,A);cases+=1
  F={S:reach(A,S,0)for S in range(1,N-1)}
  B={S:reach(A,S,g,True)for S in range(1,N-1)}
  for S,x in F.items():
   for Q,y in B.items():
    pairchecks+=1
    for u in x.keys()&y.keys():
     assert d[g]<=x[u]+y[u],(A,g,S,Q,u,d[g],x[u],y[u])
     intersections+=1
print('validated',cases,'tasks',pairchecks,'pairs',intersections,'overlapping subcube concatenations')
