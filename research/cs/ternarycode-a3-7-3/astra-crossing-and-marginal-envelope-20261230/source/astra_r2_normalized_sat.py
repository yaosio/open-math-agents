"""Exact normalized R=2 branch from independently replayed Astra crossing theorem.
R=B3-4830. Equality forces two size-five cells on disjoint triples;
normalize them to P012=000 and P345=000. All other triple cells 3/4.
Every involved coordinate has frequencies 34,33,33 with 34 at zero.
This branch spans BOTH low/high degree, no linearity or heavy hypothesis.
"""
from itertools import product,combinations
from collections import defaultdict
from pathlib import Path
from cnf_counter import CNF
C=CNF(0);W=list(product(range(3),repeat=7));X={w:C.var() for w in W};P0=((0,1,2),(0,0,0));P1=((3,4,5),(0,0,0));occ={};T3=list(combinations(range(7),3))
# Direct ball cliques, enough to enforce distance≥3 (two distinct balls
# intersect iff distance<=2); also pairwise conflict edges propagate directly.
for w,x in X.items():
 for i in range(7):
  for a in range(w[i]+1,3):C.add(-x,-X[w[:i]+(a,)+w[i+1:]])
 for i,j in combinations(range(7),2):
  for a in range(w[i]+1,3):
   for b in range(3):
    if b==w[j]:continue
    z=list(w);z[i]=a;z[j]=b;C.add(-x,-X[tuple(z)])
# Hierarchy of length-four fixed-coordinate cell counts, exact 0..3.
for T in combinations(range(7),4):
 d=defaultdict(list)
 for w,x in X.items():d[tuple(w[i] for i in T)].append(x)
 for y,q in d.items():
  occ[T,y]=[C.count(q,k) for k in (1,2,3)];C.atmost(q,3)
for T in T3:
 j=next(i for i in range(7) if i not in T);S=tuple(sorted(T+(j,)));idx=S.index(j);fives=(T==(0,1,2) or T==(3,4,5));s4=[]
 for y in product(range(3),repeat=3):
  q=[occ[S,y[:idx]+(v,)+y[idx:]] for v in range(3)];u=C.merge_unary(C.merge_unary(q[0],q[1],6),q[2],6);occ[T,y]=u
  if (T,y) in (P0,P1):C.add(u[4]);C.add(-u[5])
  else:C.add(u[2]);C.add(-u[4]);s4.append(u[3])
 C.exact(s4,17 if fives else 19)
# Pair marginals 9..12 in all 21 projections: use a non-special triple
# extending each pair; all three component cells then have 3 or4.
for T in combinations(range(7),2):
 j=next(i for i in range(7) if i not in T and tuple(sorted(T+(i,))) not in ((0,1,2),(3,4,5)));S=tuple(sorted(T+(j,)));idx=S.index(j)
 for y in product(range(3),repeat=2):
  q=[occ[S,y[:idx]+(v,)+y[idx:]][:4] for v in range(3)];u=C.merge_unary(C.merge_unary(q[0],q[1],12),q[2],12);occ[T,y]=u
for i in range(6):
 j=next(x for x in range(7) if x!=i);T=tuple(sorted((i,j)));k=T.index(i)
 for a in range(3):
  q=[occ[T,(a,b) if k==0 else (b,a)] for b in range(3)];C.exact_groups(q,34 if a==0 else 33)
# The exceptional coordinate has counts sum100; may be 34,33,33 or other.
path=Path('/tmp/a373-astra-r2-normalized.cnf');C.dump(path);Path('/tmp/a373-astra-r2-normalized.words').write_text(''.join(f'{x} {"".join(map(str,w))}\n' for w,x in X.items()));print('R2 normalized model',C.n,len(C.C),flush=True)
