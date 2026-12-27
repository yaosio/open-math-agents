"""All projective length-seven binary evaluation codes for seven distinct nonzero vectors of XOR zero."""
from itertools import combinations,permutations,product
from collections import Counter
import json
def span(B):
 L=[0]
 for x in B:L += [y^x for y in L]
 return sorted(L)
def subspaces(n,k):
 for piv in combinations(range(n),k):
  cells=[(i,j)for i,p in enumerate(piv) for j in range(p+1,n)if j not in piv]
  for x in range(1<<len(cells)):
   B=[1<<p for p in piv]
   for a,(i,j) in enumerate(cells):
    if x>>a&1:B[i]|=1<<j
   yield B
codes=set()
for k in range(7):
 for B in subspaces(6,k):
  S=tuple(span(B+[127]))
  if all(x.bit_count()>=3 for x in S if x):codes.add(S)
print('labeled relation codes',len(codes))
seen=set();reps=[]
for S in sorted(codes):
 if S in seen:continue
 orbit=set()
 for p in permutations(range(7)):
  orbit.add(tuple(sorted(sum((x>>i&1)<<p[i]for i in range(7))for x in S)))
 assert orbit<=codes;seen|=orbit
 C=[x for x in range(128)if all((x&y).bit_count()%2==0 for y in S)]
 reps.append({'relation':S,'C':C,'orbitsize':len(orbit),'weights':dict(Counter(x.bit_count()for x in C))})
assert seen==codes
print('orbit reps',len(reps))
for i,c in enumerate(reps):print(i,len(c['C']).bit_length()-1,c['orbitsize'],c['weights'])
json.dump(reps,open('astra-S7-even-codes.json','w'))
