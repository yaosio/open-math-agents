"""Exact unitary-divisor normalization using a monotone threshold closure.
Only factor the witness; sigma rows are evaluated by exact integer arithmetic.
"""
from math import gcd,prod
from itertools import combinations

def val(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

def sigma_row(p,a): return (pow(p,a+1)-1)//(p-1)
def number(f): return prod(p**a for p,a in f.items())
def denominator(f):
    m=number(f); s=prod(sigma_row(p,a) for p,a in f.items())
    return m//gcd(m,s)

def factor(m):
    f={}; p=2
    while p*p<=m:
        if m%p==0:
            a=val(m,p);f[p]=a;m//=p**a
        p=3 if p==2 else p+2
    if m>1:f[m]=1
    return f

def ledger(f):
    Q=tuple(f); rows={r:sigma_row(r,f[r]) for r in Q}
    w={r:{p:val(rows[r],p) for p in Q} for r in Q}
    total={p:sum(w[r][p] for r in Q) for p in Q}
    target={p for p in Q if f[p]>total[p]}
    slack={p:max(0,total[p]-f[p]) for p in Q}
    return Q,w,target,slack

def closure(seed,Q,w,slack):
    # Queue implementation: each vertex added once; each matrix entry
    # used at most once. O(rank^2) arithmetic per seed, O(rank^3) all seeds.
    marked={seed}; queue=[seed]; lost=dict.fromkeys(Q,0)
    for r in queue:
        for p in Q:
            if p in marked:continue
            lost[p]+=w[r][p]
            if lost[p]>slack[p]:
                marked.add(p);queue.append(p)
    return marked

def removable(f):
    Q,w,T,slack=ledger(f)
    for r in Q:
        if r not in T:
            U=closure(r,Q,w,slack)
            if not U&T:return U
    return set()

def normalize(f):
    f=f.copy(); n=denominator(f)
    while (U:=removable(f)):
        for r in U: del f[r]
        assert denominator(f)==n
    return f

def critical_paths(f):
    """A normalized witness has unique-funding squarefree paths to its
    target-or-powered core. Raises if the proved invariant fails."""
    Q,w,T,slack=ledger(f)
    core=T|{p for p in Q if f[p]>1}
    total={p:sum(w[r][p] for r in Q) for p in Q}
    result={}
    for r in sorted(Q):
        if r in core:
            result[r]=(r,);continue
        candidates=[p for p in Q if p!=r and w[r][p]>slack[p] and
                    (p in core or w[r][p]==total[p]) and
                    (p<r or (r==2 and p==3 and p in core))]
        assert candidates,(f,r,core)
        p=min(candidates)
        result[r]=(r,)+((p,) if p in core else result[p])
    # Rank bound: internal squarefree vertices have at most one
    # critical predecessor; paths terminate in the finite core slots.
    cap=sum(total[p] if p in T else f[p] for p in core)
    B=max(Q,default=2)
    assert len(set(Q)-core)<=cap*(B-1).bit_length(),(f,result,cap)
    return result

def brute(f):
    Q,w,T,slack=ledger(f); H=tuple(set(Q)-T);n=denominator(f)
    for i in range(1,len(H)+1):
        for U in combinations(H,i):
            if denominator({p:a for p,a in f.items() if p not in U})==n:return set(U)
    return set()

def test():
    import random
    rng=random.Random(162657);checks=0; deletions=0; pathcount=0
    examples=[factor(x) for x in range(1,20001)]
    primes=[2,3,5,7,11,13,17,19,23,29,31,37,43,47]
    examples += [{p:rng.randrange(1,7) for p in rng.sample(primes,rng.randrange(1,9))} for i in range(5000)]
    for f in examples:
        a=removable(f);b=brute(f)
        assert bool(a)==bool(b),(f,a,b)
        if a:
            assert denominator({p:e for p,e in f.items() if p not in a})==denominator(f)
            g=normalize(f);assert denominator(g)==denominator(f) and not brute(g)
            deletions+=1
        else:g=f
        paths=critical_paths(g)
        pathcount+=sum(len(v)>1 for v in paths.values())
        checks+=1
    print('exact subset-removal comparisons',checks,'nontrivial deletions',deletions,'critical squarefree paths',pathcount)
    # Two mutually required rows forming one jointly removable component.
    f={2:1,3:1,11:2};assert denominator(f)==121
    assert removable(f)=={2,3}
    assert normalize(f)=={11:2}
    print('joint-cycle example m=726, D=121, removable 6')
if __name__=='__main__':test()
