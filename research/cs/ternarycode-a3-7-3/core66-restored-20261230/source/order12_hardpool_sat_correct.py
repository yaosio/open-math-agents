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
# The residual pool consists of WHOLE g-orbits. Reuse the globally
# audited orbit and pair capacities, and share unary thresholds.
atlas=[];Ac=[];pair={}
for l in (p/'order12-global-orbit-caps.txt').read_text().splitlines():
 t,*v=l.split();v=list(map(int,v))
 if t=="o":
  i,a,*o=v;assert i==len(atlas);atlas.append(o);Ac.append(a)
 else:
  i,j,a=v;pair[i,j]=a
ID={x:i for i,o in enumerate(atlas) for x in o};U={}
for o in orbits:
 i=ID[o[0]];assert set(o)==set(atlas[i]);r=[I[x] for x in o];a=Ac[i]
 if a<len(r):C.atmost(r,a)
 U[i]=[C.count(r,k) for k in range(1,a+1)]
# Exact shared unary sum of all orbit counters.
groups=list(U.values())
while len(groups)>1:
 groups.sort(key=len);a,b=groups[:2];groups=groups[2:]+[C.merge_unary(a,b,need+1)]
q=groups[0] if groups else []
C.add(q[need-1] if need>0 and need<=len(q) else C.true if need==0 else -C.true)
if need<len(q):C.add(-q[need])
for i,j in combinations(sorted(U),2):
 b=pair.get((i,j))
 if b is None:continue
 for r in range(max(1,b+1-Ac[j]),min(Ac[i],b)+1):
  t=b+1-r;assert 1<=t<=Ac[j];C.add(-U[i][r-1],-U[j][t-1])
# Greedy disjoint clique partitions, a second exact cardinality representation.
# Each conflict clique can contain at most one selected vertex.
import random
rng=random.Random(373+k)
for rep in range(3):
 remaining=set(W);groups=[]
 while remaining:
  cand=set(remaining);cl=[]
  while cand:
   v=max(cand,key=lambda x:(len(edges[x]&cand),rng.random() if rep else -x))
   cl.append(I[v]);remaining.remove(v);cand&=edges[v]
  groups.append([C.count(cl,1)])
 C.exact_groups(groups,need)
 # No artificial ordering of individual word-selection bits!
# Additional exact selected triplet orbit capacities.
for l in (p/'order12-global-triple-caps.txt').read_text().splitlines():
 _,i,j,k0,a,b=l.split();i,j,k0,a,b=map(int,(i,j,k0,a,b))
 if not all(x in U for x in (i,j,k0)):continue
 if b-a<2:continue
 for r in range(Ac[i]+1):
  for t in range(Ac[j]+1):
   z=a+1-r-t
   if 0<=z<=Ac[k0]:
    C.add(-(U[i][r-1] if r else C.true),-(U[j][t-1] if t else C.true),-(U[k0][z-1] if z else C.true))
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
C.dump(p/f'order12-hardpool{k}-correct.cnf');print(k,len(W),len(orbits),need,C.n,len(C.C),flush=True)
