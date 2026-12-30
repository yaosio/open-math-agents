from itertools import product
from collections import Counter,defaultdict
from functools import lru_cache
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V]
B=[sum(1<<j for j,y in enumerate(V) if D(x,y)==4) for x in V]
P2=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
FULL=(1<<81)-1
@lru_cache(None)
def has(P,k):
 if k==0:return True
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1
  if has(P&A[i],k-1):return True
 return False
def clique(P,k,S):
 if k==0:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1;yield from clique(P&A[i],k-1,S|b)
I={v:i for i,v in enumerate(V)};Q=set()
for S in clique(A[0],8,1):
 for v in V:
  Q.add(sum(1<<I[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in range(81) if S>>i&1))
assert len(Q)==72
H=defaultdict(Counter)
def dfs(P,S,n,e,adj):
 # For n=1,2 known small catalog, max<=9 exact.
 cap=max((adj&q).bit_count() for q in Q);cap=cap if cap>=7 else next(k for k in range(min(6,adj.bit_count()),-1,-1) if has(adj,k))
 H[n][e,cap]+=1
 while P:
  b=P&-P;P^=b;i=b.bit_length()-1
  dfs(P&A[i],S|b,n+1,e+(S&B[i]).bit_count(),adj&P2[i])
dfs(A[0],1,1,0,P2[0])
H[0][0,9]=1
for n,h in sorted(H.items()):
 print('size',n,'joint',sorted(h.items()))
 for s in range(10):
  es=[e for e,c in h if c>=s]
  if es:print('bound',n,s,min(es),max(es))
