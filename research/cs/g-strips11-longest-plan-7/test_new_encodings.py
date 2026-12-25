import random,itertools
from pysat.solvers import Solver
from rank_sat import bfs
import rank_sat_literal as rl,rank_sat_minpath as rm,rank_sat_threshold as rt
rng=random.Random(13)
count=0
for n in (2,3,4):
    choices=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
    for _ in range(40):
        a={x for x in choices if rng.random()<.36};d,g,_=bfs(n,a)
        if not all(any(s>>i&1 for s in d)for i in range(n)):continue
        L=rng.choice(range(1,1<<n))
        expected=d[g]>=L
        for m in(rl,rm,rt):
            A,R,M,F=m.encode(n,L,base=a)
            with Solver(name='cadical195',bootstrap_with=F.clauses)as s:
                ans=s.solve()
                assert ans==expected,(m.__name__,n,L,d[g],a)
            count+=1
print('Passed',count,'new-encoding fixed-action equivalence tests')
