#!/usr/bin/env python3
"""Exact decision procedure extending an isotropic 10/11-dimensional partial stabilizer.
For pure distance-five, all 2557 errors of weight <=2 must have distinct syndromes.
Rank-11 is one affine GF(2) feasibility problem; rank-10 reduces via parity of four-element bins.
"""
from itertools import combinations
N=24
MASK=(1<<N)-1
def sw(x):return (x>>N)|((x&MASK)<<N)
def sp(a,b):return (a&sw(b)).bit_count()&1
single=[[(1<<i),(1<<(i+N)),(1<<i)|(1<<(i+N))] for i in range(N)]
E=[0]+[e for l in single for e in l]+[a^b for i,j in combinations(range(N),2) for a in single[i] for b in single[j]]
assert len(E)==2557
def bins(S):
    out={}
    for e in E:
        h=sum(sp(s,e)<<i for i,s in enumerate(S))
        out.setdefault(h,[]).append(e)
    return out
def linear_solve(eq):
    """Return particular solution and basis for homogeneous solutions, or None."""
    piv={}
    for v,b in eq:
        while v and v.bit_length()-1 in piv:
            a,c=piv[v.bit_length()-1];v^=a;b^=c
        if v:piv[v.bit_length()-1]=(v,b)
        elif b:return None
    # back-substitution from low pivot to high
    def complete(x,affine):
        for j,(v,b) in sorted(piv.items()):
            if ((v&x).bit_count()&1)^(b if affine else 0):x^=1<<j
        return x
    return complete(0,True),[complete(1<<j,False) for j in range(2*N) if j not in piv]
def last(S,B=None):
    if B is None:B=bins(S)
    if any(len(b)>2 for b in B.values()):return None
    eq=[(sw(s),0) for s in S]+[(sw(b[0]^b[1]),1) for b in B.values() if len(b)==2]
    return linear_solve(eq)
def penultimate(S,B=None):
    if B is None:B=bins(S)
    if any(len(b)>4 for b in B.values()):return None
    full=[b for b in B.values() if len(b)==4]
    # first extension row must split every four-bin 2+2, hence parity of all four is zero.
    eq=[(sw(s),0) for s in S]+[(sw(b[0]^b[1]^b[2]^b[3]),0) for b in full]
    return linear_solve(eq)
if __name__=='__main__':
    import sys
    from collections import Counter
    S=[int(x,16) for x in open(sys.argv[1]) if x.strip()]
    stats=Counter()
    for i,j in combinations(range(12),2):
        P=[s for k,s in enumerate(S) if k not in (i,j)]
        B=bins(P)
        stats[max(map(len,B.values()))]+=1
        sol=penultimate(P,B)
        if sol:print('feasible parity dimension',len(sol[1]),'for',i,j,'bins',Counter(map(len,B.values())))
    print('rank10 maximum bucket sizes',stats)
    stats=Counter()
    for i in range(12):
        P=[s for k,s in enumerate(S) if k!=i]
        B=bins(P);stats[max(map(len,B.values()))]+=1
        assert last(P,B) is None
    print('rank11 maximum bucket sizes',stats)
