"""Independent exact sanity check of the sign and cycle criteria (not used by Lean)."""
from itertools import permutations, product, combinations
from time import perf_counter
from random import Random

def det(A):
    n=len(A)
    total=0
    for p in permutations(range(n)):
        t=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        for i in range(n): t*=A[p[i]][i]
        total+=t
    return total

def proper_minors(A):
    n=len(A)
    return [(S,det([[A[i][j] for j in S] for i in S])) for k in range(1,n) for S in combinations(range(n),k)]

def support_cycle(A):
    n=len(A)
    cols=[[i for i in range(n) if A[i][j]] for j in range(n)]
    if any(len(col)!=1 for col in cols): return False
    v=0; seen=set()
    while v not in seen:
        seen.add(v);v=cols[v][0]
    return v==0 and len(seen)==n

def check(A,signs):
    if det(A)==0: return None
    n=len(A); m=proper_minors(A)
    p=all(x==0 for _,x in m)
    q=support_cycle(A)
    assert p==q,(A,p,q)
    if signs:
        # Direct coefficient sums for sign-scaled matrices; independently construct
        # the scaled matrices and recompute their proper minors.
        t=True
        for d in product((-1,1),repeat=n):
            B=[[d[i]*A[i][j] for j in range(n)] for i in range(n)]
            allm=proper_minors(B)
            if any(sum(v for S,v in allm if len(S)==k) for k in range(1,n)):
                t=False;break
        assert t==q,(A,t,q)
    return q

if __name__=='__main__':
    t=perf_counter()
    for n in range(1,5):
        inv=cyc=0
        for a in product((0,1),repeat=n*n):
            A=[a[i*n:(i+1)*n] for i in range(n)]
            q=check(A,n<=3)
            if q is not None:inv+=1;cyc+=q
        print(f'n={n}, binary matrices={2**(n*n)}, invertible={inv}, single cycles={cyc}',flush=True)
    rng=Random(142)
    n=4;inv=cyc=0
    for a in range(2000):
        A=[[rng.choice((-2,-1,0,1,2)) for _ in range(n)] for _ in range(n)]
        q=check(A,True)
        if q is not None:inv+=1;cyc+=q
    # All weighted Hamiltonian cycles on four vertices with signs ±1
    for p in permutations(range(1,n)):
        p=(0,)+p
        for d in product((-1,1),repeat=n):
            A=[[0]*n for _ in range(n)]
            for i in range(n): A[p[(i+1)%n]][p[i]]=d[i]
            assert check(A,True)
    print(f'n=4 random signed matrices=2000, invertible={inv}, cycles={cyc}; 96 weighted cycles verified')
    print(f'elapsed={perf_counter()-t:.3f}s')
