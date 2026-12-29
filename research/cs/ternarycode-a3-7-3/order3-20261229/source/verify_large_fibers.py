"""Independent finite verification of the 7/8-word ternary four-coordinate completion lemma.
Every nontrivial code can have two words normalized to 0000 and 0111/1111 by Hamming isometries.
"""
import itertools as it
W=list(it.product(range(3),repeat=4));D=[[sum(a!=b for a,b in zip(x,y)) for y in W] for x in W]
A=[{j for j in range(81) if D[i][j]>=3} for i in range(81)]
for anchor in (13,40):
 seed={0,anchor};pool=A[0]&A[anchor]; seen={7:set(),8:set(),9:set()}
 def extend(S,P):
  if len(S)>=7:seen[len(S)].add(tuple(sorted(S)))
  if len(S)==9:return
  P=set(P)
  while P:
   x=min(P);P.remove(x);extend(S|{x},P&A[x])
 extend(seed,pool)
 for k in (7,8):
  covers={s:[] for s in seen[k]}
  for T in seen[9]:
   for s in it.combinations(T,k):
    if seed<=set(s):covers[s].append(T)
  assert all(len(v)==1 for v in covers.values())
  for s,(T,) in covers.items():
   holes=set(range(81)) - {y for x in s for y in range(81) if D[x][y]<=1}
   assert holes=={y for x in set(T)-set(s) for y in range(81) if D[x][y]<=1}
 print('anchor',anchor, {k:len(v) for k,v in seen.items()},'all large fibers uniquely completable')
