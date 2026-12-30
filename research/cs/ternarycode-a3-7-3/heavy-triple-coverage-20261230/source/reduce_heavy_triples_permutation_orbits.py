"""Additional exact prefix S3 quotient after ordered heavy-tail normalization."""
from itertools import permutations,product
from collections import defaultdict,Counter
from pathlib import Path
V=list(product(range(3),repeat=4));I={v:i for i,v in enumerate(V)}
def bits(s):
 while s:b=s&-s;s^=b;yield b.bit_length()-1
def mask(xs):return sum(1<<i for i in xs)
def img(h,g):return sum(1<<g[i] for i in bits(h))
H0=mask([4,11,24,35,39,46,54])
R={}
for l in Path('../scratch-cache/heavy-triple-covered-capacity-survivors.txt').read_text().splitlines():
 h,*tail=l.split(':');_,ring,cover=h.split();S=tuple(mask(map(int,x.split())) for x in tail);assert S[0]==H0
 R[S]=int(cover)
needed=set(x for S in R for x in S);G=defaultdict(list)
for p in permutations(range(4)):
 for s in product((1,2),repeat=4):
  for a in V:
   g=[I[tuple((s[j]*v[p[j]]+a[j])%3 for j in range(4))] for v in V]
   h=img(H0,g)
   if h in needed:
    inv=[0]*81
    for i,j in enumerate(g):inv[j]=i
    G[h].append(inv)
assert set(G)==needed and all(len(x)==12 for x in G.values())
def canon(S):
 R=[]
 for a,b,c in permutations(S):
  R.extend((H0,img(b,g),img(c,g)) for g in G[a])
 return min(R)
C={}
for S,z in R.items():
 t=canon(S);assert R[t]==z
 C[t]=z
print('ordered-root reps',dict(Counter(R.values())),'full heavy-permutation reps',dict(Counter(C.values())))
for m in (56,57,58):print('mass',m,'ordered',sum(z>=79-m for z in R.values()),'quotient',sum(z>=79-m for z in C.values()))
with open('../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt','w') as f:
 for S,z in sorted(C.items()):
  f.write(f'case {z-12} {z}:'+':'.join(' '+' '.join(map(str,bits(s))) for s in S)+'\n')
