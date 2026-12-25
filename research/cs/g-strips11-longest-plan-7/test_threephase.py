import random,collections,heapq
from rank_sat import bfs
from test_twophase import reach
rng=random.Random(211);count=certs=0
for n in (3,4,5,6,7):
 N=1<<n;k=(n+1)//2;U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];blocks=[S for S in range(1,N)if S.bit_count()==k]
 for _ in range(30):
  A={a for a in U if rng.random()<rng.uniform(.02,.25)};d,g,_=bfs(n,A);count+=1
  pre={};suf={}
  for S in blocks:
   for x,v in reach(A,S,0).items():pre[x]=min(pre.get(x,10**9),v)
   for x,v in reach(A,S,g,True).items():suf[x]=min(suf.get(x,10**9),v)
  for T in blocks:
   md=dict(pre);q=[(c,u)for u,c in pre.items()];heapq.heapify(q)
   while q:
    c,u=heapq.heappop(q)
    if c!=md[u]:continue
    if u in suf:assert d[g]<=c+suf[u];certs+=1
    for p,e in A:
     if (T>>(e//2)&1)and (u>>(p//2)&1)==p%2:
      v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
      if c+1<md.get(v,10**9):md[v]=c+1;heapq.heappush(q,(c+1,v))
print('validated',count,'tasks',certs,'actual three-phase concatenations')
