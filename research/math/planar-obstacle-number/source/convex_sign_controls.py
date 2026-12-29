from faces import Arrangement
from convex_signs import convex_sign_incidence,robust_trap_pack
from itertools import combinations
from random import Random
from time import perf_counter
def columns(I):
    c={}
    for i,uv in enumerate(sorted(I)):
        for f in I[uv]:c[f]=c.get(f,0)|(1<<i)
    return sorted(c.values())
rng=Random(37)
for n in range(4,11):
    for r in range(10):
        P=[(i,i*i) for i in range(n)]
        E=[(i,i+1) for i in range(n-1)]+[(i,j) for i,j in combinations(range(n),2) if rng.random()<.4]
        a=Arrangement(P,E).incidence();b=convex_sign_incidence(P,E)
        assert columns(a)==columns(b)
print('70 exact convex sign-incidence vs DCEL columns agree.',flush=True)
for n in (10,20,35,50):
    P=[(i,i*i) for i in range(n+2)];E=[(i,j) for i in (0,1) for j in range(2,n+2)]
    t=perf_counter();a=Arrangement(P,E).incidence();a_t=perf_counter()-t
    t=perf_counter();b=convex_sign_incidence(P,E);b_t=perf_counter()-t
    assert columns(a)==columns(b)
    print('K2,n',n,'full DCEL',a_t,'sign-only',b_t,'ratio',a_t/b_t,flush=True)
