"""Exact enumeration of length5 zero-sum distance3 codes of size10, via normalized zero and full translation recovery."""
from itertools import product
from pathlib import Path
W=[w for w in product(range(3),repeat=5) if sum(w)%3==0];N=len(W);ix={w:i for i,w in enumerate(W)};D=lambda a,b:sum(x!=y for x,y in zip(a,b));adj=[sum(1<<j for j,b in enumerate(W) if D(a,b)>=3) for a in W];T=[];nodes=0
def dfs(P,k,S):
 global nodes
 nodes+=1
 if k==0:T.append(tuple(sorted(S)));return
 if P.bit_count()<k:return
 order=[];colors=[];q=P;nb=0
 while q:
  nb+=1;r=q
  while r:
   x=r&-r;v=x.bit_length()-1;r-=x;q-=x;r&=~adj[v];order.append(v);colors.append(nb)
 for v,c in reversed(list(zip(order,colors))):
  if c<k:return
  dfs(P&adj[v],k-1,S+[v]);P&=~(1<<v)
dfs(adj[0],9,[0]);print('normalized 10-codes',len(T),'nodes',nodes,flush=True)
G=[[ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in W] for t in W];S={tuple(sorted(g[i] for i in R)) for R in T for g in G};assert len(T)*81==len(S)*10
print('all 10-codes',len(S),flush=True)
Path('/tmp/a373-zero5-10.txt').write_text('\n'.join(' '.join(''.join(map(str,W[i])) for i in R) for R in sorted(S))+'\n')
