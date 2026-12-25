"""Independent checks of saturated core reachability plus pivot-extension counts."""
from random import Random
from itertools import product
from collections import deque
r=Random(16290);case=0;pairtest=0;reachtest=0
def reach(G):
 out=[]
 for x in range(len(G)):
  D={x};q=deque([x])
  while q:
   u=q.popleft()
   for v in G[u]:
    if v not in D:D.add(v);q.append(v)
  out.append(D)
 return out
for n in (2,3,4):
 N=1<<n;T=[{x for x in range(N)if x>>(p//2)&1==p%2}for p in range(2*n)]
 opts=[]
 for e in range(2*n):
  ps=[i for i in range(n)if i!=e//2];z={frozenset(T[e^1])}
  for c in product(range(3),repeat=n-1):
   a=set()
   for i,k in zip(ps,c):
    if k:a|=T[2*i+k-1]
   z.add(frozenset(a&T[e^1]))
  opts.append(list(z))
 def graph(G):return [{x^(1<<i)for i in range(n)if x in G[2*i+1-(x>>i&1)]}for x in range(N)]
 for _ in range(100):
  A=[r.choice(o)for o in opts];R=reach(graph(A));W=[]
  for e,a in enumerate(A):
   full=frozenset(T[e^1]);valid=[o for o in opts[e] if a<=o and all((x^(1<<(e//2))) in R[x]for x in o)]
   W.append(valid)
   direct={(o if not u else full,o if not v else full)for o,u,v in product(valid,(0,1),(0,1))}
   assert len(direct)==3*(len(valid)-(full in valid))+1;pairtest+=1
  for _ in range(10):
   B=[r.choice(w)for w in W];assert reach(graph(B))==R
   f=[r.randrange(2)for e in A];b=[r.randrange(2)for e in A];p=[r.randrange(2)for x in range(2*N)]
   def ext(C):
    G0=graph([T[e^1]if f[e]else o for e,o in enumerate(C)])
    G1=graph([T[e^1]if b[e]else o for e,o in enumerate(C)])
    return [g|({x+N}if p[x]else set())for x,g in enumerate(G0)]+[{y+N for y in g}|({x}if p[x+N]else set())for x,g in enumerate(G1)]
   assert reach(ext(A))==reach(ext(B));reachtest+=1
  case+=1
print('PASS',case,'small cores;',pairtest,'direct direction-count checks;',reachtest,'arbitrary pivot reachability controls')
