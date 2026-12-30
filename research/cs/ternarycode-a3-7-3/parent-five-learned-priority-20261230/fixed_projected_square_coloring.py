"""Exact redundant square-orientation propagation for two omitted trits.
Each occupied Hamming square has E1 sides and E2 diagonals. A proper
3-coloring must give some diagonal equal colors; over two trits both
diagonals must also differ in at least one trit. Therefore exactly one
diagonal is equal in each trit, opposite orientation in the other.
Shared diagonals propagate parity; one bit per bipartite component.
"""
from fixed_projected_coloring import build as base,F
from itertools import combinations
from collections import defaultdict
def build(W):
 C,Y=base(W);n=len(W);D=lambda a,b:sum(x!=y for x,y in zip(a,b))
 E=[set(j for j,w in enumerate(W) if D(v,w)==1) for v in W]
 A=defaultdict(set)
 for i,j in combinations(range(n),2):
  if D(W[i],W[j])!=2:continue
  B=sorted(E[i]&E[j])
  if len(B)<2:continue
  assert len(B)==2 and D(W[B[0]],W[B[1]])==2
  a=(i,j);b=tuple(B);A[a].add(b);A[b].add(a)
 col={}
 for a in A:
  if a in col:continue
  col[a]=0;Q=[a]
  for u in Q:
   for v in A[u]:
    if v not in col:col[v]=1-col[u];Q.append(v)
    elif col[v]==col[u]:C.add();return C,Y
  z=C.var()
  for i,j in Q:
   for c in range(2):
    lit=z if (col[i,j]^c)==0 else -z
    for k in range(3):
     # lit -> equal, not lit -> unequal.
     C.add(-lit,-Y[i][c][k],Y[j][c][k]);C.add(-lit,-Y[j][c][k],Y[i][c][k])
     C.add(lit,-Y[i][c][k],-Y[j][c][k])
 return C,Y
