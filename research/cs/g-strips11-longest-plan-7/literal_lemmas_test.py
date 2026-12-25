import random,collections,math
from rank_sat import bfs
rng=random.Random(9);checks=0;states=0
for n in range(2,8):
    A=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
    for _ in range(250):
        acts={a for a in A if rng.random()<rng.uniform(.03,.6)}
        d,_,_=bfs(n,acts)
        ld={i:0 for i in range(0,2*n,2)};q=collections.deque(ld)
        while q:
            p=q.popleft()
            for a,e in acts:
                if a==p and e not in ld:ld[e]=ld[a]+1;q.append(e)
        for i in range(n):
            assert ld.get(2*i+1)==min((r for s,r in d.items() if s>>i&1),default=None)
        for s,r in d.items():
            w=s.bit_count()
            assert r>=w
            for i in range(n):
                if s>>i&1:assert r>=2*ld[2*i+1]-w
            states+=1
        # Canonical guard equivalence
        normalized=set()
        for e in range(2*n):
            ps={p for p,ee in acts if ee==e}
            if (e^1) in ps or any((2*i in ps and 2*i+1 in ps)for i in range(n)):
                normalized.add((e^1,e))
            else:normalized|={(p,e)for p in ps}
        assert bfs(n,normalized)[0]==d
        checks+=1
print('BFS/literal distance and guard normalization checks',checks,'reachable states',states)
print('Raw log10 action sets n7',182*math.log10(2),'canonical log10',14*math.log10(730))
