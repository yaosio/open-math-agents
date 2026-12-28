"""Exact switching-quotient cut recurrence for McKay MO 194345.
Prior row/column cut recurrence: JustinPP142857, GitHub issue 185755.
New: independently complement each future column and pair complementary choices.
"""
from collections import Counter
from functools import cache
from itertools import groupby, product, permutations
from math import comb
import csv, sys, time


def transpose(rows, c):
    return tuple(sum(((row >> j) & 1) << i for i,row in enumerate(rows)) for j in range(c))


def distinct_orders(group):
    counts = Counter(group)
    out=[]
    def rec():
        if len(out)==len(group):
            yield tuple(out);return
        for r, k in counts.items():
            if k:
                counts[r]-=1;out.append(r)
                yield from rec()
                out.pop();counts[r]+=1
    return tuple(rec())


@cache
def canon(rows, c):
    b=len(rows)
    if b<=1 or not c: return (0,)*b
    # Invariant column weights up to independent complements.
    if b>c:
        cols=transpose(rows,c);full=(1<<b)-1
        cols=tuple(min(x, x^full, key=lambda v:(v.bit_count(),v)) for x in cols)
        cols=sorted(cols,key=int.bit_count)
        choices=[]
        for _,g in groupby(cols,key=int.bit_count):
            g=tuple(g);opts=[]
            for order in distinct_orders(g):
                for signs in product(*( (0,full) if x.bit_count()*2==b else (0,) for x in order)):
                    opts.append(tuple(x^s for x,s in zip(order,signs)))
            choices.append(tuple(set(opts)))
        return min(tuple(sorted(transpose(tuple(x for block in p for x in block),b))) for p in product(*choices))
    # Row distance profiles invariant under column complement and permutation.
    def profile(r): return tuple(sorted((r^s).bit_count() for s in rows))
    groups=[tuple(g) for _,g in groupby(sorted(rows,key=profile),key=profile)]
    best=None
    for blocks in product(*(distinct_orders(g) for g in groups)):
        order=tuple(x for block in blocks for x in block)
        a=order[0]
        cols=tuple(sorted(transpose(tuple(x^a for x in order),c)))
        if best is None or cols<best:best=cols
    return tuple(sorted(transpose(best,b)))


def graph_counts(n, stats=False):
    E=comb(n,2);T=comb(n,3);stride=T+1;width=E+1
    transitions=0;states=Counter()
    @cache
    def partial(rows):
        nonlocal transitions
        b=len(rows);states[b]+=1
        if b<=1:return 1
        c=n-b
        counts=Counter(rows)
        # Choose the rarest row as the anchor: fewest grouped choices.
        anchor=min(counts,key=lambda r:(counts[r],r))
        counts[anchor]-=1
        if not counts[anchor]:del counts[anchor]
        choices=[]
        for r,m in sorted(counts.items()):
            d=(r^anchor).bit_count();opts=[]
            for h in range(m+1):
                odd=(m-h)*d+h*(c-d)
                opts.append(((2*r,)*(m-h)+(2*r+1,)*h,h,h*stride+odd,comb(m,h)))
            choices.append(opts)
        total=0
        maxshift=(b-1)*stride+(b-1)*c
        for sel in product(*choices):
            hs=tuple(v[1] for v in sel);co=tuple(len(o)-1-h for o,h in zip(choices,hs))
            if hs>co:continue
            predecessor=tuple(sorted(r for opt in sel for r in opt[0]))
            p=canon(predecessor,c+1)
            shift=sum(v[2] for v in sel);mult=1
            for opt in sel:mult*=opt[3]
            value=partial(p)*mult
            total+=value<<(width*shift)
            if hs!=co:total+=value<<(width*(maxshift-shift))
            transitions+=1
        return total
    packed=partial((0,)*n);mask=(1<<width)-1
    result={}
    for e in range(E+1):
        for t in range(T+1):
            v=packed&mask
            if v:result[e,t]=v
            packed>>=width
    assert packed==0 and sum(result.values())==1<<E
    if stats:print('states',dict(sorted(states.items())),'total',sum(states.values()),'transitions',transitions,'canonical',canon.cache_info(),file=sys.stderr)
    partial.cache_clear();canon.cache_clear()
    return result
if __name__=='__main__':
    n=int(sys.argv[1]);start=time.perf_counter();out=graph_counts(n,True);print('elapsed',time.perf_counter()-start,file=sys.stderr)
    w=csv.writer(sys.stdout);w.writerow(['edges','odd_triples','labelled_graphs']);w.writerows((e,t,v) for (e,t),v in out.items())
