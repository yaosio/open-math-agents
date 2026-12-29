#!/usr/bin/env python3
"""Exact rational factor test; optional exhaustive tiny-order control only.

A positive criterion certifies all switchings, not a construction or root proof.
Uses the proof in notes/SPECTRAL-FACTOR-CRITERION.md plus published min support.
"""
from collections import Counter
from itertools import product
from random import Random
from time import perf_counter
import sympy as sp


def atlas_seeds(geng):
    import subprocess
    # graph6 n<63, bits by successive columns (i<j).
    for line in subprocess.check_output([geng,'-q','7'],text=True).splitlines():
        if not line or line.startswith('>'): continue
        assert ord(line[0])-63==7
        bits=[(ord(c)-63)>>k & 1 for c in line[1:] for k in range(5,-1,-1)]
        Q=sp.ones(8)-sp.eye(8); t=0
        for j in range(7):
            for i in range(j):
                if bits[t]: Q[i,j]=Q[j,i]=-1
                t+=1
        yield Q


def score(Q):
    n = Q.rows
    if Q.cols != n or Q != Q.T or any(Q[i,i] != 0 for i in range(n)) or any(abs(Q[i,j]) != 1 for i in range(n) for j in range(i+1,n)):
        raise ValueError('not Seidel')
    char = Q.charpoly().as_poly()
    const, factors = char.factor_list()
    assert sp.Poly(const, char.gens[0])*sp.prod(p**e for p,e in factors) == char
    b = sum(p.degree()-1 for p,e in factors if e==1)
    return b, sorted((p.degree(),e) for p,e in factors), n % 4 != 0 or (n>=8 and 2*b>=n) or (n>=24 and 2*b>=n-2)


def exact_moment_fibers(Q):
    """Tiny-instance audit: all moments through degree n-1, projective signs x0=+1."""
    n=Q.rows; A=[list(map(int,Q.row(i))) for i in range(n)]
    buckets=Counter()
    for tail in product((-1,1),repeat=n-1):
        x=(1,)+tail; y=x; moments=[]
        for k in range(n):
            moments.append(sum(a*b for a,b in zip(x,y)))
            y=tuple(sum(a*b for a,b in zip(row,y)) for row in A)
        buckets[tuple(moments)]+=1
    return 2*max(buckets.values())


def calibration():
    import os, shutil
    geng=os.environ.get('GENG') or shutil.which('geng')
    if not geng: raise RuntimeError('Set GENG to a nauty geng executable')
    start=perf_counter(); hist=Counter(); maxratio=0
    # Every two-graph on 8 vertices has a representative with vertex 7 isolated;
    # nauty geng covers every simple graph on the remaining 7. Some duplicate classes.
    for Q in atlas_seeds(geng):
        b, f, certified=score(Q); hist[b]+=1
        # Maximum actual moment-fiber cardinal, audited only for boundary score.
        if b>=4:
            maxfiber=exact_moment_fibers(Q)
            assert maxfiber<=2**(8-b), (b,f,maxfiber)
            maxratio=max(maxratio,maxfiber/2**(8-b))
    print('order-8 representative seeds:',sum(hist.values()),'score histogram:',sorted(hist.items()),'factor-certified:',sum(v for b,v in hist.items() if b>=4),'fiber controls matched; maximum ratio',maxratio,'seconds',round(perf_counter()-start,3))


def large_twin_controls():
    from math import factorial
    # A big switching-twin class has enormous automorphism group, so the older
    # group-size criterion cannot certify it; the new rational factor criterion can.
    for n in (24,32,48):
        t=n//2+1
        for seed in range(20):
            rng=Random(20261229+seed); Q=sp.ones(n)-sp.eye(n)
            for j in range(t,n):
                a=rng.choice((-1,1))
                for i in range(t): Q[i,j]=Q[j,i]=a
                for i in range(t,j): Q[i,j]=Q[j,i]=rng.choice((-1,1))
            b,f,cert=score(Q)
            if b==n//2-1:
                assert cert
                print('large-twin boundary n',n,'twin class',t,'seed',seed,'factor degrees/multiplicities',f,'score',b,'aut group size at least',factorial(t),'certified by improved threshold',flush=True)
                break
        else: print('no boundary control n',n)


def random_scores():
    rng=Random(20261229)
    for n in (12,16,24,32,48,64,96,128):
        Q=sp.zeros(n)
        for i in range(n):
            for j in range(i): Q[i,j]=Q[j,i]=rng.choice((-1,1))
        start=perf_counter(); b,f,cert=score(Q)
        print('random n',n,'factor degrees/multiplicities',f,'score',b,'certified',cert,'seconds',round(perf_counter()-start,5),flush=True)

if __name__=='__main__':
    random_scores()
    large_twin_controls()
    calibration()
