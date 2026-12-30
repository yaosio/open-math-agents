"""Build a cardinality SAT instance for one exact remaining compatible pool."""
from cnf_counter import CNF
from pathlib import Path
from functools import lru_cache
from itertools import permutations,combinations
import sys
k=int(sys.argv[1]);p=Path('../scratch-cache')
a=list(map(int,(p/f'order12-hardpool{k}.txt').read_text().split()));W=a[1:];assert len(W)==a[0]
core=list(map(int,(p/f'order12-hardcore{k}.txt').read_text().split()))
@lru_cache(None)
def digits(w):return tuple(w//3**i%3 for i in range(6,-1,-1))
def hd(x,y):return sum(a!=b for a,b in zip(digits(x),digits(y)))
assert all(hd(x,y)>=3 for x,y in combinations(core,2))
assert all(hd(x,y)>=3 for x in W for y in core)
C=CNF(len(W));I={x:i+1 for i,x in enumerate(W)}
edges={x:{y for y in W if x!=y and hd(x,y)<3} for x in W}
for x in W:
 for y in edges[x]:
  if x<y:C.add(-I[x],-I[y])
P=list(permutations(range(3)));pi=[3,4,2,1,0,5,6];s=[5,5,4,2,2,3,0]
def g(x):
 a=digits(x);b=[0]*7
 for i in range(7):b[pi[i]]=P[s[i]][a[i]]
 return sum(v*3**(6-i) for i,v in enumerate(b))
seen=set();orbits=[]
for x in W:
 if x in seen:continue
 o=[];v=x
 while v not in o:o.append(v);v=g(v)
 assert all(v in I for v in o);seen.update(o);orbits.append(o)
need=(int(sys.argv[2]) if len(sys.argv)>2 else 100)-len(core)
C.exact_groups([[I[x] for x in o] for o in orbits],need)
def alpha(vs):
 n=len(vs);adj=[sum(1<<j for j,y in enumerate(vs) if y in edges[x]) for x in vs]
 @lru_cache(None)
 def f(m):
  if not m:return 0
  i=max((j for j in range(n) if m>>j&1),key=lambda j:(m&adj[j]).bit_count());b=1<<i
  if not m&adj[i]:return 1+f(m^b)
  return max(f(m^b),1+f(m&~(b|adj[i])))
 return f((1<<n)-1)
# All exact one- and two-orbit bounds.
for i,o in enumerate(orbits):
 for j in range(i,len(orbits)):
  v=o if i==j else o+orbits[j]
  C.atmost([I[x] for x in v],alpha(v))
# Symmetry breaking, choose lexicographically greatest selection of the g orbit
# of each completion. A fresh Boolean e means all previous pairs equal.
perm={x:x for x in W}
for r in range(1,12):
 perm={x:g(y) for x,y in perm.items()}
 if all(x==y for x,y in perm.items()):continue
 e=C.true
 for x in W:
  a,b=I[x],I[perm[x]]
  if a==b:continue
  C.add(-e,a,-b)
  z=C.var();C.add(-z,e);C.add(-z,-a,b);C.add(-z,a,-b);C.add(-e,-a,-b,z);C.add(-e,a,b,z);e=z
C.dump(p/f'order12-hardpool{k}.cnf');print(k,len(W),len(orbits),need,C.n,len(C.C),flush=True)
