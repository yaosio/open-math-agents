#!/usr/bin/env python3
"""Independent exact certificate verifier of an overlapping weighted cover.
Floating LP is not trusted, all caps and multiplicities are validated."""
from verify_certificate import *
from collections import Counter
from decimal import Decimal,localcontext

# Upward rounding of positive rationals to fixed integer scale (no floats).
def ceilscaled(x,scale):
    return (x.numerator*scale+x.denominator-1)//x.denominator

def verify_fractional(path):
    C=json.load(open(path));t=C['cutoff'];D=C['denominator']
    assert t%2==0 and t>=6 and isinstance(D,int) and D>0
    ps=[p for p in range(5,t) if isprime(p)]
    S=set(ps)
    opts={p:options(p,t) for p in ps}
    mx={p:max(d.values()) for p,d in opts.items()}
    multiplicities=Counter();groups=[];counts=0;bad=0
    for w,g in C['weighted_groups']:
        assert isinstance(w,int) and w>0 and len(set(g))==len(g) and set(g)<=S
        for p in g:multiplicities[p]+=w
        v,test,reject,_=solve_group(g,opts)
        groups.append((w,v/prod(mx[p] for p in g)))
        counts+=test;bad+=reject
    assert max(multiplicities.values(),default=0)<=D
    lam=Q(t+1,t);tail=Q(2*(t-1),2*(t-1)-1);two=1+Q(1,2**114)
    # base = all single-variable bounds; weighted group cap factors are ≤1.
    base=prod(mx.values())*tail*two
    # Rounding upward makes arithmetic smaller, without trusting approximation.
    scale=10**20
    num=1;den=1
    for w,r in groups:
        num*=ceilscaled(r,scale)**w;den*=scale**w
    factor=Q(num,den)
    def excludes(a):
        b=Q(ceilscaled(base*lam**a,scale),scale)
        return b**D*factor < 2**D
    lo=230;hi=2000
    assert excludes(lo)
    while excludes(hi):hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if excludes(mid):lo=mid
        else:hi=mid
    assert excludes(lo) and not excludes(lo+1)
    print(f'exact weighted group exclusion 231..{lo}; denominator={D}, groups={len(groups)}, assignments={counts}, rejected={bad}, max multiplicity={max(multiplicities.values())}')
    with localcontext() as ctx:
        ctx.prec=22
        br=base*lam**lo
        rr=Decimal(factor.numerator)/Decimal(factor.denominator)
        print('cap at bound ≈',Decimal(br.numerator)/Decimal(br.denominator)*rr**(Decimal(1)/D))
    return lo
if __name__=='__main__':verify_fractional(sys.argv[1])
