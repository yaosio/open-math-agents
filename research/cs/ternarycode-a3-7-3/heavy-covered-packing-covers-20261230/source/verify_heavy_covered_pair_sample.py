"""Independent full graph maximum-clique bounds and all submatching sums
on 100 recorded candidate-domain samples. No paircap recursion reused."""
from itertools import product,combinations
from functools import lru_cache
from pathlib import Path
import time
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));H=[0,4,8];hd=lambda a,b:sum(x!=y for x,y in zip(a,b));U=[p for p in P if all(hd(p,P[h])>=2 for h in H)];edges=[(i,j) for i,j in combinations(range(12),2) if hd(U[i],U[j])==1]
def bits(m):
 while m:b=m&-m;m^=b;yield b.bit_length()-1
@lru_cache(None)
def cap(a,b=-1):
 if b>=0 and a>b:return cap(b,a)
 W=[(0,)+V[i] for i in bits(a)]
 if b>=0:W += [(1,)+V[i] for i in bits(b)]
 n=len(W);A=[sum(1<<j for j,y in enumerate(W) if hd(x,y)>=3) for x in W];best=0
 # Independent colored branch-and-bound for general compatibility graph.
 def go(p,k,na,nb):
  nonlocal best
  best=max(best,k)
  x=p;order=[];color=[];c=0
  while x:
   q=x;c+=1
   while q:
    z=q&-q;i=z.bit_length()-1;x^=z;q&=x&~A[i];order.append(i);color.append(c)
  for i,z in zip(reversed(order),reversed(color)):
   if k+z<=best:return
   g=W[i][0]
   if (na if g==0 else nb)<6:go(p&A[i],k+1,na+(g==0),nb+(g==1))
   p^=1<<i
 go((1<<n)-1,0,0,0);return best
n=0;t=time.monotonic()
for l in Path('/tmp/a373-heavy-fixed-covered-pair-audit-sample.log').read_text().splitlines():
 if not l.startswith('AUDIT '):continue
 s=l.split();k=int(s[1]);claimed=int(s[3]);m=[(int(a)<<64)|int(b) for a,b in (x.split(':') for x in s[5:])];assert len(m)==12
 C=[cap(q) for q in m];D={(i,j):cap(m[i],m[j]) for i,j in edges}
 @lru_cache(None)
 def match(S):
  if not S:return 0
  i=min(S);T=S-{i};return min([C[i]+match(T)]+[v+match(T-{j}) for (a,j),v in D.items() if a==i and j in T])
 exact=match(frozenset(range(12)));assert exact<=claimed,(k,exact,claimed);n+=1
 print('audit leaf',k,'independent',exact,'claimed',claimed,flush=True)
assert n==100;print('PASS',n,'secs',time.monotonic()-t)
