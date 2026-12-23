"""Exact mixed-core inversion using Standrik's squarefree denominator recursion.
Independent implementation; extension: clipped-valuation profile DP for
minimum squarefree completion of an arbitrary fixed positive core.
https://www.alphaxiv.org/abs/2612.squarefree-abundancy-inversion
Ordinary algorithm; Lean projection ledger in DenominatorProjection.lean.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from sympy import factorint, divisor_sigma, primerange

@lru_cache(None)
def sig(n): return int(divisor_sigma(n))
def D(n): return n//gcd(n,sig(n))
@lru_cache(None)
def fac(n): return {int(p):int(a) for p,a in factorint(n).items()}
def sf(n): return n>0 and all(e==1 for e in fac(n).values())
def v(p,n):
    a=0
    while n%p==0: a+=1; n//=p
    return a
def sqdiv(n):
    ds=[1]
    for p in fac(n): ds += [p*d for d in ds]
    return ds
def prime_profile(n, coords): return tuple(min(cap,v(p,n)) for p,cap in coords)

def profiles_for_core(A, forbidden=1, modulus=1):
    """Return f(d): clipped credit profile -> (smallest B, count B).
    B squarefree, D(B)=d, gcd(B,A*forbidden)=1. Key also carries sigma(B) mod modulus."""
    assert A>0 and forbidden>0 and modulus>0
    coords=tuple(sorted(fac(D(A)).items()))
    @lru_cache(None)
    def f(d):
        if d<=0 or not sf(d) or D(d)!=d: return {}
        if d<=3:
            base={1:[1,6],2:[2],3:[3]}
            ans={}
            for B in base[d]:
                if gcd(A*forbidden,B)!=1: continue
                key=(*prime_profile(sig(B),coords),sig(B)%modulus)
                old=ans.get(key,(B,0))
                ans[key]=(min(old[0],B),old[1]+1)
            return ans
        p=max(fac(d)); e=d//p
        if p<=3:
            return {}
        if (A*forbidden)%p==0: return {}
        pprof=prime_profile(p+1,coords)
        ans={}
        # Different branches have distinct child denominator, so counts add.
        for r in sqdiv(p+1):
            x=e*r
            if gcd(e,r)!=1: continue
            for key,(B,cnt) in f(x).items():
                assert B%p!=0
                key2=(*tuple(min(cap,j+k) for (_,cap),j,k in zip(coords,key,pprof)),key[-1]*(p+1)%modulus)
                value=p*B
                old=ans.get(key2,(value,0))
                ans[key2]=(min(old[0],value),old[1]+cnt)
        return ans
    return coords,f

def complete(A,n, forbidden=1, modulus=1, allowed=None):
    """(minimum full witness in fixed core, number of completions), or (None,0).
    No size bound on B, no rank restriction on B, no direct-funding assumption."""
    assert A>0 and n>0 and forbidden>0 and modulus>0
    if gcd(A,forbidden)!=1: return None,0
    nA=gcd(A,n); nB=n//nA; SA=sig(A); DA=D(A)
    if DA%nA or not sf(nB) or gcd(nB,A*SA)!=1: return None,0
    coords,f=profiles_for_core(A,forbidden,modulus)
    demand=prime_profile(DA//nA,coords)
    best=None; count=0
    for d in sqdiv(SA):
        if gcd(d,A*nB)!=1: continue
        db=nB*d
        if gcd(db,SA)!=d: continue
        
        for key,(B,cnt) in f(db).items():
            if key[:-1]!=demand: continue
            residue=SA*key[-1]%modulus
            if allowed is not None and residue not in allowed: continue
            m=A*B
            assert D(m)==n and sf(B) and gcd(A,B)==1 and gcd(m,forbidden)==1
            assert sig(m)%modulus==residue
            best=m if best is None else min(m,best)
            count+=cnt
    return best,count

if __name__=='__main__':
    for n,m in [(210,26611200),(90,71280),(20,480),(117,702),(5,5),(6,18)]:
        A=prod(p**e for p,e in fac(m).items() if e>=2)
        res=complete(A,n)
        print('n',n,'core',A,'minimum',res[0],'completions',res[1],flush=True)
        assert res[0] is not None and res[0]<=m
    # Independently enumerate all squarefree B supported by primes <= 19.
    # For queries where every prime factor of n*sigma(A) <=19, the
    # largest-prime survival lemma guarantees completeness of this box.
    tested=0
    for A in [1,4,8,9,16,25,27,36,49,64,81,100,121,125,144]:
        pp=[int(p) for p in primerange(2,20) if A%p]
        allB=[1]
        for p in pp: allB += [p*b for b in allB]
        data={}
        for B in allB:
            n=D(A*B)
            if max(fac(n*sig(A)),default=1)>19: continue
            old=data.get(n,(A*B,0))
            data[n]=(min(A*B,old[0]),old[1]+1)
        for n,res in data.items():
            assert complete(A,n)==res,(A,n,complete(A,n),res)
            tested+=1
        for n in range(1,50):
            if max(fac(n*sig(A)),default=1)>19: continue
            assert complete(A,n)==data.get(n,(None,0))
            tested+=1
    print('exact independent fixed-core tests',tested,flush=True)

    constrained=0
    for A in [1,4,9,16,25,27,36,81]:
        pp=[int(p) for p in primerange(2,20) if A%p]
        allB=[1]
        for p in pp: allB += [p*b for b in allB]
        for q in [3,5,7,11,13]:
            data={}
            for B in allB:
                m=A*B
                if gcd(m,q)!=1 or sig(m)%q==0: continue
                n=D(m)
                if max(fac(n*sig(A)),default=1)>19: continue
                old=data.get(n,(m,0));data[n]=(min(m,old[0]),old[1]+1)
            for n,res in data.items():
                assert complete(A,n,q,q,set(range(1,q)))==res,(A,n,q,res)
                constrained+=1
            for n in range(1,30):
                if max(fac(n*sig(A)),default=1)>19: continue
                assert complete(A,n,q,q,set(range(1,q)))==data.get(n,(None,0))
                constrained+=1
    print('clean-extension controls',constrained,flush=True)
