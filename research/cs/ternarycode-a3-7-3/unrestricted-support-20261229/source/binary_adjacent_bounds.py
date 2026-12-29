from itertools import combinations
from functools import lru_cache
from collections import Counter
import time
def d(a,b):return (a^b).bit_count()
def maxclique(pool):
 adj=[sum(1<<i for i,y in enumerate(pool) if d(x,y)>=3) for x in pool]
 best=0;nodes=0
 def rec(P,n):
  nonlocal best,nodes
  nodes+=1
  if nodes>50000:raise TimeoutError
  if not P:best=max(best,n);return
  order=[];color=[];c=0;Q=P
  while Q:
   c+=1;A=Q
   while A:
    b=A&-A;v=b.bit_length()-1;order.append(v);color.append(c);Q^=b;A&=~(b|adj[v])
  for v,c in reversed(list(zip(order,color))):
   if n+c<=best:return
   rec(P&adj[v],n+1);P&=~(1<<v)
 rec((1<<len(pool))-1,0);return best
# representative through zero; all equivalent overlaps tested by enumerating source code under all coordinate permutations implicitly.
for n,k in [(3,2),(4,2),(5,3),(5,4),(6,5),(6,6),(6,7),(6,8)]:
 hist={};samples=0;t=time.monotonic()
 pairs=[(v,a) for v in range(3,8) for a in range(min(n,v)+1) if n+v-2*a in (1,2)]
 @lru_cache(None)
 def cap(v,a,ps):
  need=3-(n+v-2*a);mask=(1<<a)-1
  pool=[x for x in range(1<<v) if all(d(x&mask,p)>=need for p in ps)]
  try:return maxclique(pool)
  except TimeoutError:return {3:2,4:2,5:4,6:8,7:16}[v]
 def rec(C,P):
  global samples
  if len(C)==k:
   samples+=1
   for v,a in pairs:
    mask=(1<<a)-1;ps=tuple(sorted({x&mask for x in C}))
    j=cap(v,a,ps);hist.setdefault((v,a),Counter())[j]+=1
   return
  while len(C)+len(P)>=k:
   x=P[0];P=P[1:];rec(C+[x],[y for y in P if d(x,y)>=3])
 rec([0],[x for x in range(1<<n) if x.bit_count()>=3])
 print(n,k,samples, {p:dict(c) for p,c in hist.items()},'seconds',time.monotonic()-t,flush=True)
