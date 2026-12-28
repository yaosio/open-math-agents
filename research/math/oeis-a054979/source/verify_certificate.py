#!/usr/bin/env python3
"""Independent exact verifier; does not import the certificate generator.
Groups are arbitrary disjoint prime sets. All local multipliers and constraints
are derived here afresh. No logarithm/floating arithmetic decides the bound."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from functools import lru_cache
import json,sys,time

def isprime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def valuation(x,p):
    assert x>0
    v=0
    while x%p==0:x//=p;v+=1
    return v

def exponential_sum(p,a):
    return sum(p**d for d in range(1,a+1) if a%d==0)

def options(p,t):
    # 0 is the relaxed option: exponent absent, 1, 5, >=7, or dominated.
    result={0:1+Q(1,p**3*(p-1))}
    lam=Q(t+1,t)
    for a in (2,3,4,6):
        S=exponential_sum(p,a)
        if S%3:
            cap=Q(S,p**a)/lam**valuation(S,2)
            if cap>result[0]: result[a]=cap
    return result

def solve_group(g,opts,incoming2=None):
    # Enforce the exact necessary sum of incoming valuations in this group,
    # not the generator's list of forbidden pairs and triples.
    incoming2=incoming2 or {}
    charges={(p,a,q):valuation(exponential_sum(p,a),q) for p in g
             for a in opts[p] if a for q in g if p!=q}
    best=Q(0)
    tested=0; rejected=0; beststates=None
    for states in product(*(opts[p] for p in g)):
        tested+=1
        ok=True
        for q,b in zip(g,states):
            if b and incoming2.get(q,0)+sum(charges[p,a,q] for p,a in zip(g,states) if p!=q and a)>=b:
                ok=False;break
        if not ok:rejected+=1;continue
        v=prod(opts[p][a] for p,a in zip(g,states))
        if v>best:best=v;beststates=states
    assert best>0
    return best,tested,rejected,beststates

def verify(path):
    st=time.monotonic()
    C=json.load(open(path)); t=C['cutoff']
    assert t%2==0 and t>=6
    ps=[p for p in range(5,t) if isprime(p)]
    groups=[tuple(g) for g in C['groups']]
    flat=[p for g in groups for p in g]
    assert len(flat)==len(set(flat)) and set(flat)<=set(ps)
    groups += [(p,) for p in ps if p not in flat]
    opts={p:options(p,t) for p in ps}
    base=[]; total=Q(1); checked=failed=0
    for g in groups:
        v,c,r,_=solve_group(g,opts)
        base.append(v);total*=v;checked+=c;failed+=r
    # Every odd prime >=t is odd >t. For a>=3 all gap terms have
    # exponent distance >=2, so residual <=1+1/[p(p-1)].
    # Sum of residual increments <=1/[2(t-1)] by odd telescoping.
    tail=Q(2*(t-1),2*(t-1)-1)
    # A=v_2(n)>=231 by cited previous proof. R_2<1+2^-114.
    two=1+Q(1,2**114)
    lam=Q(t+1,t)
    total*=tail*two
    a=230
    while total*lam**(a+1)<2:a+=1
    assert total*lam**a<2
    assert total*lam**(a+1)>=2
    print(f'cutoff={t}, primes={len(ps)}, nontrivial_groups={len(C["groups"])}, group_assignments={checked}, rejected={failed}')
    print(f'Exact exclusion 231<=A<={a}; total_cap_at_A≈{float(total*lam**a):.12f}; next≈{float(total*lam**(a+1)):.12f}')
    print(f'elapsed={time.monotonic()-st:.3f}s')
    return t,ps,groups,opts,base,total,a
if __name__=='__main__':verify(sys.argv[1])
