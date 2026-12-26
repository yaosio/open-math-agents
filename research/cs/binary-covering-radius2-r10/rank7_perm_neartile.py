"""Exact 8-point permutation graph types, near-tiling pair adjacency."""
from itertools import permutations
from collections import deque,Counter
from pathlib import Path
import json
P=list(permutations(range(8)));pid={p:i for i,p in enumerate(P)}
# AGL3 generators: translations e_i, coordinate swaps, elementary shear
G=[]
for i in range(3):G.append(tuple(x^(1<<i)for x in range(8)))
for i,j in [(0,1),(1,2)]:
 G.append(tuple(x^(((x>>i)^(x>>j))&1)*((1<<i)|(1<<j))for x in range(8)))
G.append(tuple(x^(((x>>1)&1)<<0)for x in range(8)))
O=[-1]*len(P);reps=[];orbits=[]
for i,p in enumerate(P):
 if O[i]>=0:continue
 idx=len(reps);reps.append(p);q=deque([i]);O[i]=idx;o=[]
 while q:
  j=q.popleft();p=P[j];o.append(j)
  for g in G:
   for h in [tuple(p[g[x]]for x in range(8)),tuple(g[p[x]]for x in range(8))]:
    k=pid[h]
    if O[k]<0:O[k]=idx;q.append(k)
 orbits.append(o)
def rank(p):
 span={0}
 for x in range(8):
  a=x|((p[x]^p[0])<<3)
  if a not in span:span|={a^v for v in span}
 return len(span).bit_length()-1
def cross(p,q):
 return sum(len({p[x]^q[x^a]for x in range(8)})for a in range(8))
for i,p in enumerate(reps):print(i,p,'rank',rank(p),'orbit',len(orbits[i]),flush=True)
R=[]
for i,p in enumerate(reps):
 c=Counter();adj=[]
 for j,q in enumerate(P):
  v=cross(p,q)
  if v>=56:c[(O[j],v)]+=1;adj.append((j,v))
 print('rep',i,'neighbors',sorted(c.items()),flush=True)
 R.append(adj)
Path(__file__).with_name('rank7-perm-neartile.json').write_text(json.dumps({'representatives':reps,'ranks':list(map(rank,reps)),'orbits':O,'adj':R}))
