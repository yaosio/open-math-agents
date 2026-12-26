"""Tiny exact redundancy bounds for rank2 and rank4 hyperbolic cases."""
from itertools import combinations,combinations_with_replacement
from math import comb
# rank2 hyperbolic: balanced 2-space fiber sizes2 or4; two possible double directions
out=[]
for c in range(9):
 r=16-2*c
 for a in range(r+1):
  b=r-a
  v=2*(comb(a,2)+comb(b,2))+4*c*r+12*comb(c,2)+r+6*c-(3 if c else min(2,r))
  out.append((v,a,b,c))
print('rank2 minimum redundancy lower bound',min(out))
assert min(out)[0]==126
# rank4: all eight fibers size4. Directions of affine2-flats whose coefficients vanish on U.
U=[3,7,11,12,13,14]
S=set()
for a,b in combinations(range(1,16),2):
 L=frozenset((0,a,b,a^b))
 if all(sum((-1)**((u&x).bit_count()&1)for x in L)==0 for u in U):S.add(L)
S=sorted(S,key=lambda x:sorted(x));assert len(S)==6
print('rank4 directions',S)
best=min((sum(16-len({a^b for a in S[i]for b in S[j]})for i,j in combinations(T,2))+48-len(set.union(*(set(S[i])-{0}for i in T))),T)for T in combinations_with_replacement(range(len(S)),8))
print('rank4 minimum redundancy lower bound',best)
assert best[0]==123
