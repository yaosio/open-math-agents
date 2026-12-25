"""Necessary direct-shortcut patterns for geodesics on <=4 variables.
For 4-variable length15 (Hamiltonian), patterns are sufficient too:
every vertex visited, and every available edge advances along path by
at most one position. For shorter lengths, off-path shortcuts ignored,
so absence of all compatible patterns is a sound upper bound.
"""
import sys,collections
from pathlib import Path
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
lo=int(sys.argv[2]) if len(sys.argv)>2 else 8;N=1<<n
T=[sum(1<<p for p in range(2*n)if (u>>(p//2)&1)==p%2)for u in range(N)]
full=(1<<(2*n))-1;patterns=collections.defaultdict(set);counts=collections.Counter()
def pattern(P):
 k=len(P)-1;a=[full^(1<<e)for e in range(2*n)]
 for i,u in enumerate(P):
  for v in P[i+2:]:
   d=u^v
   if d and not(d&(d-1)):
    e=2*(d.bit_length()-1)+(v>>(d.bit_length()-1)&1);a[e]&=~T[u]
 cl=[set()for _ in a]
 for u,v in zip(P,P[1:]):
  j=(u^v).bit_length()-1;e=2*j+(v>>j&1);c=a[e]&T[u]
  if not c:return
  if any(x&c==x for x in cl[e]):continue
  cl[e]={x for x in cl[e]if x&c!=c};cl[e].add(c)
 counts[k]+=1;patterns[k,P[-1]].add((tuple(a),tuple(tuple(sorted(x))for x in cl)))
def dfs(P,seen):
 k=len(P)-1
 if k>=lo:pattern(P)
 for j in range(n):
  v=P[-1]^(1<<j)
  if not(seen>>v&1):dfs(P+[v],seen|1<<v)
dfs([0],1)
print('passing paths',sorted(counts.items()))
print('unique patterns by length',[(l,sum(len(v)for(k,g),v in patterns.items()if k==l))for l in range(lo,N)])
with open(f'cube{n}-catalog-{lo}.txt','w')as f:
 for(l,g),ps in sorted(patterns.items(),reverse=True):
  for a,cl in sorted(ps):
   print(l,g,*a,*[z for c in cl for z in (len(c),*c)],file=f)
