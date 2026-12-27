"""Independent coverage replay for S7 evaluation codes and maps."""
import json
from itertools import permutations,product
CODES=json.load(open('astra-S7-even-codes.json'));MAPS=json.load(open('astra-S7-map-orbits.json'))
# enumerate subspaces by extending each existing subspace with all vectors outside, not RREF
L={frozenset([0])};allrel=set()
while L:
 N=set()
 for U in L:
  R=frozenset(U|{x^127 for x in U})
  if all(x.bit_count()>=3 for x in R if x):allrel.add(R)
  for a in range(1,64):
   if a not in U:N.add(frozenset(U|{x^a for x in U}))
 L=N
print('independent all labeled',len(allrel))
perms=list(permutations(range(7)))
def mapv(x,p):return sum((x>>i&1)<<p[i]for i in range(7))
covered=set()
for i,d in enumerate(CODES):
 R=set(d['relation']);orb={frozenset(mapv(x,p)for x in R)for p in perms}
 assert not covered&orb and orb<=allrel;covered|=orb
 C=set(d['C']);assert C=={x for x in range(128)if all((x&y).bit_count()%2==0 for y in R)}
 G=[p for p in perms if {mapv(x,p)for x in C}==C]
 lookup=[{x:mapv(x,p)for x in C}for p in G]
 target={(a,b,h)for a,b in product(C,repeat=2)for h in range(4)}
 seen=set()
 for a,b,h in MAPS[i]:
  # Change U basis: new first and second are e,f; negative vector coordinates change inversely.
  I=[0,a,b,a^b];O=set()
  for e,f in product((1,2,3),repeat=2):
   if e==f:continue
   j=[0,e,f,e^f].index(h)
   for T in lookup:O.add((T[I[e]],T[I[f]],j))
  assert not seen&O and O<=target;seen|=O
 assert seen==target
 print('PASS',i,'relation orbit',len(orb),'maps',len(MAPS[i]),'raw',len(target))
assert covered==allrel
