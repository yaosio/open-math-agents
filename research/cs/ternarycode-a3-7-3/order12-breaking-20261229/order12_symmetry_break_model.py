"""Near a known order-12 group (LTS public board #3320116), allow a bounded
number of broken cyclic orbits, but otherwise all words in a selected orbit.
This searches the entire restricted near-symmetric family, not local edits.
"""
from itertools import product,permutations,combinations
from cnf_counter import CNF
from binary_count import binsum,exact,le
import sys,json
P=list(permutations(range(3)));pi=list(map(int,'3421056'));s=list(map(int,'5542230'));W=list(product(range(3),repeat=7));I={w:i for i,w in enumerate(W)}
def g(x):
 y=[0]*7
 for i in range(7):y[pi[i]]=P[s[i]][x[i]]
 return tuple(y)
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
O=[];seen=set()
for w in W:
 if w in seen:continue
 o=[];v=w
 while v not in o:o.append(v);v=g(v)
 assert v==w;seen.update(o);O.append(o)
assert sum(map(len,O))==2187 and max(map(len,O))==12
print('orbits',len(O),'eligible',sum(all(hd(a,b)>=3 for a,b in combinations(o,2)) for o in O),'internal eligible capacity',sum(len(o) for o in O if all(hd(a,b)>=3 for a,b in combinations(o,2))),flush=True)
# Exact weighted clique compatibility, find known size99 parent by threshold DFS.
Q=[o for o in O if all(hd(a,b)>=3 for a,b in combinations(o,2))];weights=list(map(len,Q));A=[sum(1<<j for j,p in enumerate(Q) if all(hd(a,b)>=3 for a in o for b in p)) for o in Q];best=None;nodes=0
def dfs(mask,w,chosen):
 global best,nodes
 nodes+=1
 if w>=99:best=[I[z] for i in chosen for z in Q[i]];return True
 if not mask:return False
 order=[];bounds=[];q=mask;cap=0
 while q:
  z=q;cl=[]
  while z:
   b=z&-z;i=b.bit_length()-1;cl.append(i);z-=b;q-=b;z&=~A[i]
  cap+=max(weights[i] for i in cl)
  for i in cl:order.append(i);bounds.append(cap)
 for i,b in reversed(list(zip(order,bounds))):
  if w+b<99:return False
  if dfs(mask&A[i],w+weights[i],chosen+[i]):return True
  mask&=~(1<<i)
 return False
ok=dfs((1<<len(Q))-1,0,[]);print('known99 reconstruction',ok,'nodes',nodes,'size',len(best) if best else None,flush=True)
if best is not None:
 assert all(hd(W[a],W[b])>=3 for a,b in combinations(best,2));open(sys.argv[1]+'.seed','w').write(' '.join(map(str,best)))
if len(sys.argv)<3:sys.exit()
# Fixed full code size100, literal conflicts, projected support exact groups.
C=CNF(2187);X=[C.var() for _ in range(729)]
for i in range(729):
 q=[3*i+c+1 for c in range(3)];C.add(-X[i],*q)
 for x in q:C.add(-x,X[i])
 for a,b in combinations(q,2):C.add(-a,-b)
# Generate all conflict pairs via changing one/two coords; no O(N^2) loop.
for i,w in enumerate(W):
 for d in (1,2):
  for coords in combinations(range(7),d):
   for v in product(*[tuple(x for x in range(3) if x!=w[c]) for c in coords]):
    p=list(w)
    for c,a in zip(coords,v):p[c]=a
    j=I[tuple(p)]
    if j>i:C.add(-i-1,-j-1)
# exact projected size100 using cardinality groups 3x3 tables, each ≤3.
groups=[]
for i in range(0,729,9):q=X[i:i+9];C.atmost(q,3);groups.append([C.count(q,k) for k in (1,2,3)])
C.exact_groups(groups,100)
flags=[]
for o in O:
 if len(o)==1:continue
 b=C.var();flags.append(b);v=[I[w]+1 for w in o]
 for i,a in enumerate(v):z=v[(i+1)%len(v)];C.add(-a,z,b);C.add(a,-z,b)
C.atmost(flags,int(sys.argv[2]));C.dump(sys.argv[1]);print('model',C.n,len(C.C),'max broken orbits',sys.argv[2],flush=True)
