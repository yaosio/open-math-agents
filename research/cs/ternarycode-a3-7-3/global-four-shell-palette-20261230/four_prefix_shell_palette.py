"""Exact disjoint packing of tail-cliques in a full/double 4-prefix shell.
For t center words, normalize to t of 000,111,222. Neighbor tails avoid
radius1 balls of center and are distinct. Catalogue max #pairs for
a given #triples; unselected/singletons may fill remaining sites.
"""
from itertools import product,combinations
from functools import lru_cache
P=list(product(range(3),repeat=3));R=((0,)*3,(1,)*3,(2,)*3)
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
for t in (1,2,3):
 Q=[w for w in P if all(D(w,r)>=2 for r in R[:t])]
 Z=[(sum(1<<Q.index(x) for x in A),len(A)) for n in (2,3) for A in combinations(Q,n) if all(D(x,y)>=3 for x,y in combinations(A,2))]
 @lru_cache(None)
 def dp(rem):
  if not rem:return {(0,0)}
  x=rem&-rem;out=dp(rem^x).copy()
  for M,n in Z:
   if M&x and M&rem==M:out|={(a+(n==2),b+(n==3)) for a,b in dp(rem^M)}
  return out
 S=dp((1<<len(Q))-1)
 out=[(b,max(a for a,bb in S if bb==b)) for b in sorted({b for a,b in S})]
 assert out=={1:[(0,10),(1,8),(2,7),(3,5),(4,4)],2:[(0,6),(1,3),(2,0)],3:[(0,2),(1,1),(2,0)]}[t]
 print(t,'tail candidates',len(Q),'max pairs per triple count',out,'states',dp.cache_info().currsize)
