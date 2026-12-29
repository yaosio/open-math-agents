"""Independent critical support/isometry verifier using row partitions.
No geometric edge normalization or graph atlas enumeration is reused.
"""
from itertools import combinations,permutations,product
from collections import Counter
from math import factorial,prod
import sys
def digits(x):return tuple((x//3**j)%3 for j in range(5,-1,-1))
def check(V):
 W=list(map(digits,V));n=len(W);E=[]
 for i,j in combinations(range(n),2):
  d=sum(a!=b for a,b in zip(W[i],W[j]));assert d>=2
  if d==2:E.append((i,j))
 def color(skip):
  ee=[(i,j) for i,j in E if i!=skip and j!=skip]
  return any(all(c[i]!=c[j] for i,j in ee) for c in product(range(3),repeat=n))
 assert not color(-1)
 assert all(color(i) for i in range(n))
def invariants(V):
 W=list(map(digits,V));n=len(W)
 ps=[]
 for j in range(6):
  b=tuple(sorted(sum(1<<i for i in range(n) if W[i][j]==a) for a in range(3) if any(w[j]==a for w in W)))
  ps.append(b)
 base=tuple(sorted(ps));best=base;aut=0
 for p in permutations(range(n)):
  G=[0]*(1<<n)
  for m in range(1,1<<n):
   q=m&-m;G[m]=G[m^q]|1<<p[q.bit_length()-1]
  t=tuple(sorted(tuple(sorted(G[m] for m in b)) for b in ps))
  if t==base:aut+=1
  if t<best:best=t
 aut*=prod(factorial(k) for k in Counter(ps).values())*prod(factorial(3-len(b)) for b in ps)
 assert (factorial(6)*factorial(3)**6)%aut==0
 return best,factorial(6)*factorial(3)**6//aut
def read(path,canon):
 out={}
 for line in open(path):
  a=list(map(int,line.split()));n=a[0];V=a[2:] if canon else a[1:];assert len(V)==n;check(V)
  key,orbit=invariants(V)
  if canon:assert a[1]==orbit and key not in out
  out[key]=(n,orbit)
 return out
A=read(sys.argv[1],False);B=read(sys.argv[2],True);assert A==B
print('Verified every representative; independent canonical/orbit totals')
for n in sorted({n for n,o in B.values()}):
 print(n,sum(k==n for k,o in B.values()),sum(o for k,o in B.values() if k==n))
