"""Exact i=8 branch with affine B an F2 3-subspace.
By translation B contains0. Exact outside tiling forces B∩ωB=0, so GL(4,4)
normalizes B=F2-span(e1,e2,e3). D directions then correspond to complete mappings
of F2^3 (a permutation A of 8 points with b+A(b) also a permutation).
"""
from itertools import permutations
from collections import Counter
from pg4_i8 import IDX,NORM,cover,verify,I2P,ALL

B=[sum(((b>>i)&1)<<(2*i)for i in range(3))for b in range(8)]
BH=sum(I2P[IDX[v]]for v in B[1:]) # projective directions of B nonzero
hist=Counter();cm=0
for a in permutations(range(8)):
    if len({b^x for b,x in enumerate(a)})!=8:continue
    cm+=1
    D=[]
    for b,x in enumerate(a):
        v=1<<6
        for i in range(3):v|=(((x>>i)&1)|(((b>>i)&1)<<1))<<(2*i)
        D.append(IDX[NORM[v]])
    C=cover(D)|BH
    holes=85-C.bit_count();hist[holes]+=1
    if holes==0:verify(D,B)
print('complete mappings',cm,'H holes distribution',dict(sorted(hist.items())))
