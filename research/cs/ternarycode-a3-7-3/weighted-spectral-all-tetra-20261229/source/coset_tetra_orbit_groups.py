"""Constructive subgroup orbit pools for 9 remaining syndrome tetra classes.
A group comprises all translates by a 1-dimensional kernel subspace (3 words).
Find >=34 compatible groups, or 33 plus one singleton. Exact per-pool
upper bounds can be checked cheaply before a bounded clique search."""
from pathlib import Path
s=Path(__file__).with_name('coset_tetra_verify.py').read_text();exec(s[:s.index('counts=np.array')])
from scipy.optimize import linprog
from itertools import combinations
import time
skip={(0,1,3,5,7,9,12),(0,1,5,7,8,9,12),(0,1,5,8,10,11,12)}
def enc(w):
 return int(np.array(w,dtype=np.int64)@np.array([729,243,81,27,9,3,1]))
out=Path('/tmp/a373-coset-tetra-orbit-pools.txt').open('w');meta=[];t=time.monotonic()
for s in live:
 if s in skip:continue
 H=np.array([P[i] for i in s]).T;syn=W@H.T%3;L=W[np.all(syn==0,axis=1)];K=W[np.any(np.all(syn[:,None,:]==T[None,:,:],axis=2),axis=1)]
 assert len(L)==81 and len(K)==324
 G=[]
 for u in L[1:]:
  if next(x for x in u if x)!=1:continue
  G.append(u)
 assert len(G)==40
 # Compute conflicts via precomputed all weight <=2 differences. A quotient
 # group conflict iff at least one translated pair differs in <=2.
 D2=W[(D>=1)&(D<=2)]
 for idx,u in enumerate(G):
  C={}
  for w in K:
   a=min(enc((w+i*u)%3) for i in range(3));C.setdefault(a,[]).append(enc(w))
  assert len(C)==108 and all(len(v)==3 for v in C.values())
  groups=sorted(C);ix={x:i for i,x in enumerate(groups)};lookup={z:i for i,x in enumerate(groups) for z in C[x]}
  edges=set()
  for i,x in enumerate(groups):
   dst=((W[x]+D2)%3)@np.array([729,243,81,27,9,3,1],dtype=np.int64)
   for y in dst:
    j=lookup.get(int(y))
    if j is not None and i!=j:edges.add(tuple(sorted((i,j))))
  # a singleton from each coset can be normalized to its lex least word
  singles=[enc(K[np.flatnonzero(np.all(K@H.T%3==a,axis=1))[0]]) for a in T]
  # adjacency includes each orbit and words at distance <3 of selected singleton
  ban=[]
  for x in singles:
   B={lookup[x]}
   for w in D2:
    j=lookup.get(enc((W[x]+w)%3))
    if j is not None:B.add(j)
   ban.append(sorted(B))
  n=len(meta);meta.append((s,tuple(map(int,u)),groups,[C[x] for x in groups],singles,edges,ban))
  print(n,108,len(edges),file=out)
  for a,b in sorted(edges):print(a,b,file=out)
  for B in ban:print(len(B),*B,file=out)
  print('case',n,s,'dir',idx,'edges',len(edges),flush=True)
out.close()
import json
json.dump([dict(s=s,u=u,groups=groups,words=words,singles=singles) for s,u,groups,words,singles,edges,ban in meta],open('/tmp/a373-coset-tetra-orbit-meta.json','w'))
print('total',len(meta),'seconds',time.monotonic()-t)
