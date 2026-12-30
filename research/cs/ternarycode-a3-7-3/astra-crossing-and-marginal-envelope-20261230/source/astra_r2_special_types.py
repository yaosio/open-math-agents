"""Exact full signed-special tensor enumeration for Astra R=2 (all B2).
Independent literal slice-combination enumeration, symmetry quotient S3×C2^3.
"""
from itertools import combinations,product,permutations
from collections import Counter
from pathlib import Path
import json
W=list(product(range(3),repeat=3));I={w:i for i,w in enumerate(W)};Q=[]
for a in range(3):Q.append(list(combinations([i for i,w in enumerate(W) if w[0]==a and i!=0],3)))
G=[]
for p in permutations(range(3)):
 for s in product((1,2),repeat=3):G.append([I[tuple(w[p[j]]*s[j]%3 for j in range(3))] for w in W])
assert len(G)==48
literal=[];orbits={};hist=Counter();oh=Counter()
for a,b,c in product(*Q):
 x=a+b+c
 if any(sum(W[i][j]==k for i in x)!=3 for j in (1,2) for k in range(3)):continue
 D=[]
 for j,k in combinations(range(3),2):
  d=[sum(W[i][j]==u and W[i][k]==v for i in x)-int(u==v==0) for u,v in product(range(3),repeat=2)];D.append(d)
 if any(min(d)<0 for d in D):continue
 h=sum(d[0] for d in D);assert h in (0,1);b2=sum(v*(v-1)//2 for d in D for v in d);key=min(sum(1<<g[i] for i in x) for g in G);literal.append(sum(1<<i for i in x));hist[h,b2]+=1
 if key not in orbits:orbits[key]=(h,b2);oh[h,b2]+=1
assert len(literal)==len(set(literal))==1296 and len(orbits)==35
print('literal',len(literal),'orbits',len(orbits),'hist',sorted(hist.items()),'orbit hist',sorted(oh.items()),flush=True)
O=[{'mask':k,'h':v[0],'pair_excess':v[1]} for k,v in sorted(orbits.items())];Path('/tmp/a373-astra-r2-special-types.json').write_text(json.dumps(O));print('type masks:',' '.join(str(x['mask']) for x in O));print('630 ordered type pairs')
