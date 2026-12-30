"""Enumerate every Hamming isometry preserving the five-word normalized
anchor0 as a SET. The three constant coordinates can be permuted and
their nonzero symbols independently flipped. Four varying coordinates
have a 4D Hamming stabilizer enumerated exactly. Emit full ambient
word permutation for each stabilizer element.
"""
import itertools as I,json,sys
from pathlib import Path
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
A=set(tuple(W[i][3:]) for i in json.load(open(sys.argv[1]))['reps'][0]);maps=[]
for p in I.permutations(range(4)):
 for g in I.product(list(I.permutations(range(3))),repeat=4):
  B={tuple(g[k][w[p[k]]] for k in range(4)) for w in A}
  if B==A:maps.append((p,g))
print('tail stabilizer',len(maps),flush=True)
R=[]
for p,g in maps:
 for q in I.permutations(range(3)):
  for s in I.product((1,2),repeat=3):
   T=[ix[tuple(w[q[i]]*s[i]%3 for i in range(3))+tuple(g[k][w[3+p[k]]] for k in range(4))] for w in W]
   assert len(set(T))==2187
   R.append(T)
assert len(set(map(tuple,R)))==len(R)
with open(sys.argv[2],'w') as f:
 print(len(R),file=f)
 for T in R:print(*T,file=f)
print('full stabilizer',len(R),flush=True)
