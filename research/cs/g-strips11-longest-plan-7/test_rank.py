"""Adversarial equivalence checks against brute BFS on small fixed/allowed-action instances."""
import itertools,random
from pysat.solvers import Solver
import rank_sat,rank_sat_compact,rank_sat_saturated
rng=random.Random(20261225)
def check(mod,n,L,base,free):
    A,R,M,F=mod.encode(n,L,base=base,free=free)
    with Solver(name='cadical195',bootstrap_with=F.clauses)as s:
        ans=s.solve()
        if ans:
            model=set(x for x in s.get_model() if x>0)
            acts={a for a,v in A.items()if v in model}
            d,g,_=mod.bfs(n,acts);assert d[g]>=L
        return ans
count=0
for i in range(80):
    n=rng.choice([2,3,4]);univ=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
    base={a for a in univ if rng.random()<.25}
    d,g,_=rank_sat.bfs(n,base);lim=d[g]
    L=min((1<<n)-1,max(1,lim+rng.choice([-1,0,1])))
    for mod in (rank_sat,rank_sat_compact,rank_sat_saturated):
        assert check(mod,n,L,base,None)==(lim>=L),(mod.__name__,n,L,lim,base)
        count+=1
# For n=2, free one variable touches all actions except two, so independently
# enumerate all subsets of the remaining ten. Compare saturated and other SAT.
for i in range(12):
    n=2;univ=[(p,e)for p in range(4)for e in range(4)if p!=e];free={i%2};base={a for a in univ if rng.random()<.4};var=[a for a in univ if {a[0]//2,a[1]//2}&free];fixed=base-set(var)
    maxd=0
    for mask in range(1<<len(var)):
        acts=fixed|{a for j,a in enumerate(var)if mask>>j&1}
        d,g,_=rank_sat.bfs(n,acts);maxd=max(maxd,d[g])
    L=rng.choice([1,2,3])
    for mod in (rank_sat,rank_sat_compact,rank_sat_saturated):
        assert check(mod,n,L,base,free)==(maxd>=L),(mod.__name__,L,maxd)
        count+=1
print('Passed',count,'SAT/BFS consistency checks')
