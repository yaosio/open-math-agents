from faces import Arrangement
from cover import minimum_cover
from itertools import combinations
from random import Random
from time import perf_counter
rng=Random(49)
for t in range(100):
    a=3+rng.randrange(8);b=2+rng.randrange(10)
    I={i:{j for j in range(b) if rng.random()<.35} or {rng.randrange(b)} for i in range(a)}
    s,_=minimum_cover(I)
    brute=next(r for r in range(b+1) if any(all(set(S)&v for v in I.values()) for S in combinations(range(b),r)))
    assert len(s)==brute
print('100 exact cover vs exhaustive subset controls agree.')
for n in (6,12,20):
    P=[(i,i*i) for i in range(n+2)];E=[(i,j) for i in (0,1) for j in range(2,n+2)]
    g=Arrangement(P,E);s,meta=minimum_cover(g.incidence());assert len(s)==1
    print('convex hub-first K2,n',n,'cover',s,meta)
