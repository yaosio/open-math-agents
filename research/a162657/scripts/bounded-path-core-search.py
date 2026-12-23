"""Exact fixed-core squarefree completion by a bounded number of paths.
The core includes all target primes and every auxiliary of exponent >=2.
Returns a witness factorization or None (provably no squarefree completion).
Factoring sigma rows is required; no exponent or prime cutoff is used.
"""
from collections import deque
from math import prod
from itertools import combinations

def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def factor(n):
    f={};p=2
    while p*p<=n:
        if n%p==0:
            f[p]=val(n,p);n//=p**f[p]
        p=3 if p==2 else p+2
    if n>1:f[n]=1
    return f

def row(p,a):return (p**(a+1)-1)//(p-1)
def num(f):return prod(p**a for p,a in f.items())
def D(f):
    from math import gcd
    m=num(f);return m//gcd(m,prod(row(p,a) for p,a in f.items()))

def setup(core,target):
    assert set(target)<=set(core) and all(a>0 for a in target.values())
    assert all(a>0 and (p in target or a>=2) for p,a in core.items())
    V={p:sum(val(row(r,e),p) for r,e in core.items()) for p in core}
    delta={p:core[p]-t-V[p] for p,t in target.items()}
    debt={p:max(0,e-V[p]) for p,e in core.items() if p not in target}
    if min(delta.values(),default=0)<0:return None
    K=sum(delta.values())+sum(debt.values())
    return K,delta,debt

def search(core,target):
    data=setup(core,target)
    if data is None:return None
    K,delta,debt=data
    if K==0:
        assert D(core)==num(target);return core.copy()
    if K!=1:raise ValueError('residual budget must be <=1')
    end_target=next((p for p,v in delta.items() if v),None)
    end_power=next((p for p,v in debt.items() if v),None)
    roots=set().union(*(set(factor(row(r,a))) for r,a in core.items()))-set(core)
    parent={r:None for r in roots};queue=deque(sorted(roots))
    while queue:
        r=queue.popleft();credits={p:val(r+1,p) for p in target}
        # A one-unit target repair must be exact; preceding rows are quiet.
        quiet=not any(credits.values())
        terminal=(end_target is not None and credits==delta) or (end_power is not None and quiet and (r+1)%end_power==0)
        if terminal:
            path=[];x=r
            while x is not None:path.append(x);x=parent[x]
            witness=core|dict.fromkeys(path,1)
            assert D(witness)==num(target),(core,target,path)
            return witness
        if not quiet:continue
        # Edges between squarefree auxiliary vertices always descend in a
        # minimal completion: 2->3 would leave an unnecessary binary pair.
        for s in factor(r+1):
            if s<r and s not in core and s not in parent:
                parent[s]=r;queue.append(s)
    return None

def search_paths(core,target):
    """Exact arbitrary residual-budget search by at most K disjoint
    descending paths; no prime or exponent cutoff. K=1 uses the BFS.
    For K>1 this can still be expensive; no polynomial claim in K."""
    data=setup(core,target)
    if data is None:return None
    K,initial_t,initial_p=data
    if K<=1:return search(core,target)
    terminals=tuple(core); T=set(target); C=set(core)
    V0={p:sum(val(row(r,e),p) for r,e in core.items()) for p in core}
    R0=set().union(*(set(factor(row(r,a))) for r,a in core.items()))-C
    row_factors={}; row_credits={}
    def factors(r):
        if r not in row_factors:row_factors[r]=set(factor(r+1))
        return row_factors[r]
    def credit(r):
        if r not in row_credits:row_credits[r]={p:val(r+1,p) for p in terminals}
        return row_credits[r]
    seen=set()
    def recurse(H,remaining_t,remaining_p,used,last):
        # Positive credits never decrease across chosen rows, so a
        # target-overcredit branch cannot be repaired downstream.
        if not any(remaining_t.values()) and not any(remaining_p.values()):
            w=core|dict.fromkeys(H,1);assert D(w)==num(target);return w
        if used>=K:return None
        key=(frozenset(H),used,last)
        if key in seen:return None
        seen.add(key)
        roots=(R0|set().union(*(factors(r) for r in H)))-C-H
        for r in sorted(roots,reverse=True):
            if last is not None and r>=last:continue
            def extend(path,rt,rp):
                s=path[-1];c=credit(s)
                if any(c[p]>rt[p] for p in T):return None
                nt={p:rt[p]-c[p] for p in T}
                np={p:max(0,rp[p]-c[p]) for p in rp}
                critical_end=any(c[p]>0 and rt[p]>0 for p in T) or any(c[p]>0 and rp[p]>0 for p in rp)
                if critical_end:
                    out=recurse(H|set(path),nt,np,used+1,r)
                    if out is not None:return out
                for x in sorted(factors(s)-C-H-set(path),reverse=True):
                    if x>=s:continue
                    out=extend(path+(x,),nt,np)
                    if out is not None:return out
                return None
            out=extend((r,),remaining_t,remaining_p)
            if out is not None:return out
        return None
    return recurse(set(),initial_t,initial_p,0,None)

def reachable(core):
    seen=set().union(*(set(factor(row(r,a))) for r,a in core.items()))-set(core)
    queue=list(seen)
    for r in queue:
        for s in factor(r+1):
            if s not in core and s not in seen:seen.add(s);queue.append(s)
    return sorted(seen)

def brute(core,target):
    S=reachable(core);n=num(target)
    for k in range(len(S)+1):
        for U in combinations(S,k):
            w=core|dict.fromkeys(U,1)
            if D(w)==n:return w
    return None

def test():
    import random
    rng=random.Random(162657);cmp=0;positive=0;negative=0;longest=0;ex=None
    for _ in range(12000):
        primes=rng.sample([2,3,5,7,11,13,17,19,23,29,31],rng.randrange(1,5))
        core={p:rng.randrange(1,6) for p in primes}
        V={p:sum(val(row(r,a),p) for r,a in core.items()) for p in core}
        base={p:max(0,core[p]-V[p]) for p in core}
        for p in list(core):
            if base[p]==0:continue
            t=base.copy();t[p]-=1;t={p:v for p,v in t.items() if v}
            if any(a==1 and p not in t for p,a in core.items()):continue
            data=setup(core,t)
            if data is None or data[0]!=1:continue
            if len(reachable(core))>12:continue # exhaustiveness test only, NOT solver cutoff
            aa=search(core,t);bb=brute(core,t)
            assert bool(aa)==bool(bb),(core,t,aa,bb)
            cmp+=1
            if aa:
                positive+=1;ln=len(set(aa)-set(core))
                if ln>longest:longest=ln;ex=(core,t,aa)
            else:negative+=1
            if cmp>=5000:break
        if cmp>=5000:break
    print('exact K=1 comparisons',cmp,'solved',positive,'impossible',negative,'longest helper path',longest)
    print('longest example',ex)
def test_paths():
    import random
    rng=random.Random(162657);cmp=0;pos=0;neg=0;counts={};maxh=0;example=None
    for _ in range(20000):
        primes=rng.sample([2,3,5,7,11,13,17,19,23,29,31],rng.randrange(1,5))
        core={p:rng.randrange(1,6) for p in primes}
        V={p:sum(val(row(r,a),p) for r,a in core.items()) for p in core}
        base={p:max(0,core[p]-V[p]) for p in core}
        chosen=[p for p in primes if base[p]>0]
        if not chosen:continue
        t=base.copy()
        for j in range(rng.randint(2,3)):
            a=[p for p in chosen if t[p]>0]
            if not a:break
            t[rng.choice(a)]-=1
        t={p:v for p,v in t.items() if v}
        if any(a==1 and p not in t for p,a in core.items()):continue
        data=setup(core,t)
        if data is None or data[0] not in (2,3):continue
        if len(reachable(core))>11:continue # exhaustiveness test only
        aa=search_paths(core,t);bb=brute(core,t)
        assert bool(aa)==bool(bb),(core,t,aa,bb)
        cmp+=1;counts[data[0]]=counts.get(data[0],0)+1
        if aa:
            pos+=1;h=len(set(aa)-set(core))
            if h>maxh:maxh=h;example=core,t,aa
        else:neg+=1
        if cmp>=3000:break
    print('exact K=2/3 comparisons',cmp,counts,'solved',pos,'impossible',neg,'largest helper count',maxh)
    print('largest example',example)
if __name__=='__main__':
    test();test_paths()
