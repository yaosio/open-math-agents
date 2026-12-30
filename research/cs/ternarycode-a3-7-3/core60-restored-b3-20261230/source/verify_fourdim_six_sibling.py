"""Independently classify size6 4D codes by adjacent-slice capacity.
Translation normalizes 0000. Any size6 slice with neighbor size>=5
must have each selected word in a distance4 matching."""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
F=list(product(range(3),repeat=4))
hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(F) if hd(x,y)>=3) for x in F]
Ball=[sum(1<<j for j,y in enumerate(F) if hd(x,y)<=1) for x in F]
ALL=(1<<81)-1;stats=Counter();nodes=0
@lru_cache(None)
def alpha(P):
 if not P:return 0
 q=P&-P;i=q.bit_length()-1
 return max(alpha(P^q),1+alpha(P&A[i]))
def dfs(P,C,pool):
 global nodes
 nodes+=1
 if len(C)==6:
  bound=alpha(pool);degree=tuple(sorted(sum(hd(F[i],F[j])==4 for j in C) for i in C))
  stats[bound,degree]+=1
  if bound>=5:assert degree==(1,)*6
  return
 if len(C)+P.bit_count()<6:return
 while P:
  b=P&-P;P^=b;i=b.bit_length()-1;dfs(P&A[i],C+[i],pool&~Ball[i])
dfs(A[0],[0],ALL&~Ball[0]);print('nodes',nodes,'cliques',sum(stats.values()),'cache',alpha.cache_info())
for k,v in sorted(stats.items()):print(k,v)
