"""Small exact local checks for genuine 16/33 tiling rank7/8 reductions."""
from itertools import combinations
from collections import Counter
# 8-point affine circuit of rank6 has only affine3 complements.
C=[0,1,2,4,8,16,32,63];D={a^b for a,b in combinations(C,2)}
Q=set(range(1,64))-D
hist=Counter();nodes=0
def rec(S,A):
    global nodes
    nodes+=1
    if len(S)==8:
        span={0}
        for a in S:
            if a not in span:span|={v^a for v in span}
        hist[len(span).bit_length()-1]+=1
        return
    if len(S)+len(A)<8:return
    while A:
        a=min(A);A=A-{a}
        rec(S+[a],{b for b in A if a^b not in D})
rec([0],Q)
assert hist=={3:30}
print('rank6 circuit complement ranks:',hist,'nodes',nodes)
# Periodic rank6 tile quotient size8, affine rank5; 6 planes maximum.
S=set(range(1,32));planes={frozenset((a,b,a^b))for a,b in combinations(S,2)}
base={0,1,2,4,8,16};hist=Counter();count=0
for x,y in combinations(set(range(32))-base,2):
    B=base|{x,y};D={a^b for a,b in combinations(B,2)};P=[p for p in planes if not p&D]
    hist[len(P)]+=1
    if len(P)==6:
        assert set(Counter(v for p in P for v in p).values())=={2}
        count+=1
assert hist=={0:225,2:90,6:10}
assert count==10
print('rank5 periodic quotient complement counts:',hist, 'each of 10 six-plane shapes covers 9 directions twice')
