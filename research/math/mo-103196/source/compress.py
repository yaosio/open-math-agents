"""Remove independently shifted common dilation before trellis construction."""
from math import gcd
from functools import reduce
from free_distance import free_distance,multiply

def support(p):
    out=[]
    while p:
        b=p&-p
        out.append(b.bit_length()-1);p^=b
    return out

def compress(gs):
    supports=[support(g) for g in gs]
    offsets=[s[0] if s else 0 for s in supports]
    normalized=[[i-a for i in s] for s,a in zip(supports,offsets)]
    h=reduce(gcd,(i for s in normalized for i in s),0) or 1
    core=[sum(1<<(i//h) for i in s) for s in normalized]
    return h,offsets,core

def solve(gs):
    h,offsets,core=compress(gs)
    c=free_distance(core)
    lifted=sum(1<<(i*h) for i in support(c['minimizer']))
    assert sum(multiply(g,lifted).bit_count() for g in gs)==c['minimum']
    return dict(dilation=h,offsets=offsets,core_certificate=c,lifted_minimizer=lifted)

if __name__=='__main__':
    gs=[sum(1<<(1000*i+a) for i in support(g)) for g,a in zip([0o133,0o171,0o145],[0,12,37])]
    c=solve(gs)
    print('original max degree',max(g.bit_length()-1 for g in gs))
    print('dilation',c['dilation'],'reduced states',c['core_certificate']['states'],'min weight',c['core_certificate']['minimum'])
