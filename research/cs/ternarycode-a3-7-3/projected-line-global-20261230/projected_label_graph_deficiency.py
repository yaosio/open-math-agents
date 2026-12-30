"""Exact edge-deficiency bound for any subset of occupied five-prefixes.

Map the deleted coordinates (a,b) -> (a+b,a-b) in F3^2. Each
visible D1 edge maps to an edge of the 3x3 rook graph H(2,3).
Neighbors of any occupied vertex are distinct labels: their visible
pair distance <=2. Thus every pair of adjacent label classes gives a
matching. If n_i is the count of each label, the induced visible graph
on ANY subset with n vertices and e edges obeys
D=4n-2e >= sum_{ij edge}|n_i-n_j|.
Integer layer-cake: sum variation is sum over thresholds of boundary
in the rook graph; each layer of size k has at least b[k] crossing edges.
Total layer sizes = n. Shortest paths on residues mod9 give the sharp
lower bound b[n%9] (full layers cost zero). This implies that a
4-regular component's size is divisible by 9. Conditions also hold
for arbitrary occupied subsets, not necessarily components.
"""
import itertools as I
P=list(I.product(range(3),repeat=2))
E=[(i,j) for i,j in I.combinations(range(9),2) if sum(a!=b for a,b in zip(P[i],P[j]))==1]
b=[min(sum((i in Q)!=(j in Q) for i,j in E) for Q in I.combinations(range(9),r)) for r in range(10)]
assert b==[0,4,6,6,8,8,6,6,4,0]
d=[0]+[999]*8
for _ in range(9):
 for s,r in I.product(range(9),range(1,9)):
  d[(s+r)%9]=min(d[(s+r)%9],d[s]+b[r])
assert d==b[:9]
print('exact boundary by residue',d)
