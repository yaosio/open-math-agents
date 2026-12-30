"""Enumerate all minimal forbidden connected size-six fiber patterns.
For an edge between two size-six fibers the common three-tail-code triangle
is forced. Require different tail-code colors whenever prefix d <= 2.
A connected component admits at most one such coloring up to permutation:
given edge colors, every neighbor of either endpoint is forced to color 2.
"""
from itertools import product,combinations
from collections import Counter
P=list(product(range(3),repeat=3));N=len(P)
D=[[sum(a!=b for a,b in zip(p,q)) for q in P] for p in P]
adj=[sum(1<<j for j in range(N) if D[i][j]==1) for i in range(N)]
close=[sum(1<<j for j in range(N) if 0<D[i][j]<=2) for i in range(N)]
def bits(m):
 while m:
  b=m&-m;m^=b;yield b.bit_length()-1
def feasible(m):
 # Every component independently colors. Need no condition between
 # disconnected components; relaxing them is safe.
 while m:
  a=(m&-m).bit_length()-1
  if not adj[a]&m:m^=1<<a;continue
  b=(adj[a]&m&-(adj[a]&m)).bit_length()-1
  C={a:0,b:1};stack=[(a,b),(b,a)]
  while stack:
   u,v=stack.pop()
   for w in bits(adj[v]&m&~(1<<u)):
    q=3-C[u]-C[v]
    if w in C:
     if C[w]!=q:return False
    else:C[w]=q;stack.append((v,w))
  for i,j in combinations(C,2):
   if C[i]==C[j] and D[i][j]<=2:return False
  for i in C:m^=1<<i
 return True
def connected(m):
 seen=m&-m;todo=seen
 while todo:
  b=todo&-todo;todo^=b;x=b.bit_length()-1
  q=adj[x]&m&~seen;seen|=q;todo|=q
 return seen==m
good={1<<i for i in range(N)};bad=set();log=[]
for k in range(1,11):
 log.append((k,len(good)))
 if not good:break
 nextset=set()
 for m in good:
  nh=0
  for i in bits(m):nh|=adj[i]
  for j in bits(nh&~m):nextset.add(m|1<<j)
 good=set()
 for m in nextset:
  if feasible(m):good.add(m)
  elif all(feasible(m^(1<<j)) for j in bits(m)):bad.add(m)
print('connected feasible sets by size',log)
print('minimal forbidden connected sets',Counter(m.bit_count() for m in bad))
assert not good
for m in bad:assert connected(m) and not feasible(m) and all(feasible(m^(1<<i)) for i in bits(m))
# Independently verify all bad masks by exhaustive colorings.
def brute(m):
 arr=list(bits(m));a,b=arr[0],next(j for j in arr[1:] if D[arr[0]][j]==1)
 rest=[i for i in arr if i not in (a,b)]
 for vals in product(range(3),repeat=len(rest)):
  c=dict(zip([a,b]+rest,[0,1]+list(vals)))
  if all(c[i]!=c[j] or D[i][j]==3 for i,j in combinations(arr,2)):return True
 return False
assert all(not brute(m) for m in bad)
for m in sorted(bad):
 print('bad',*bits(m))
