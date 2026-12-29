"""Independent actual-vertex enumeration of all disconnected square pairs, literal coloring."""
from verify_connected_atlas import *
from itertools import combinations,product
F0=[tuple(map(int,w)) for w in F];ix={w:i for i,w in enumerate(F0)}
# Directly find squares in the Hamming graph instead of constructing from coordinates.
squares=set()
for a,b in combinations(range(243),2):
 if E[a,b]!=2:continue
 c=tuple(np.flatnonzero(N[a]&N[b]));assert len(c)==2
 squares.add(tuple(sorted((a,b,*c))))
assert len(squares)==2430
A=tuple(ix[w] for w in [(0,0,0,0,0),(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0)])
n=0;t=time.monotonic()
for B in squares:
 if any(E[a,b]<2 for a,b in product(A,B)):continue
 n+=1;assert feasible(tuple(sorted(A+B)))
assert n==1695
print('all',n,'literal disconnected square configurations feasible; sec',time.monotonic()-t)
