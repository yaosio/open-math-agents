"""Enumerate root-centered minimal odd wheels in six ternary coordinates.
Each selected root's distance-two neighbors require a bipartite graph.
All pairwise d>=2 required; radius-one ball cliques already forbidden.
"""
from itertools import product,combinations
import numpy as np,time,json
from pathlib import Path
F=np.array(list(product(range(3),repeat=6)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=-1)
N=np.flatnonzero(D[0]==2).tolist();B={v:set(np.flatnonzero(D[v]<=1)) for v in [0]+N};A={v:set(w for w in N if D[v,w]==2) for v in N};R={v:set(w for w in N if D[v,w]>=3) for v in N}
tri=[]
for a,b,c in combinations(N,3):
 if b in A[a] and c in A[a]&A[b]:
  if not (B[0]&B[a]&B[b]&B[c]):tri.append((0,a,b,c))
print('nonball K4 at zero',len(tri),flush=True)
W=set()
for a in N:
 for b in A[a]:
  if b<a:continue
  for c in (A[b]&R[a]):
   if c<a:continue
   for d in (A[c]&R[a]&R[b]):
    if d<a:continue
    for e in A[d]&A[a]&R[b]&R[c]:
     if e<a or e<b:continue
     W.add(tuple(sorted((0,a,b,c,d,e))))
print('chordless 5-wheel centered at zero',len(W),flush=True)
json.dump({'k4':tri,'wheel5':sorted(W)},open('/tmp/a373-puncture6-local-wheels.json','w'))
