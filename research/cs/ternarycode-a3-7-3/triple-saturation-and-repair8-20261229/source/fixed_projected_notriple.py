"""Independent geometry-only sign model for fixed projected sets with no full triples anywhere."""
from fixed_projected_coloring import build as base
from itertools import combinations,permutations,product
def build(W):
 C,Y=base(W);n=len(W);ix={w:i for i,w in enumerate(W)};seen=set()
 for i,j in combinations(range(n),2):
  a,b=W[i],W[j];k=sum(x!=y for x,y in zip(a,b))
  if k>3:continue
  z=tuple(x if x==y else 3-x-y for x,y in zip(a,b))
  h=ix.get(z)
  if h is None:continue
  q=tuple(sorted((i,j,h)))
  if q in seen:continue
  seen.add(q)
  if k==1:C.add()
  elif k==2:
   for c in range(2):
    for a in range(3):
     for p in permutations(range(3)):C.add(*[-Y[i][c][a] for i in q],*[-Y[i][1-c][t] for i,t in zip(q,p)])
  else:
   for a,b in product(range(3),repeat=2):C.add(*[-Y[i][0][a] for i in q],*[-Y[i][1][b] for i in q])
 return C,Y
