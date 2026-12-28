"""Distance-matrix quotient of the exact cut DP for MO194345.
The cut's pairwise row Hamming distances are a sufficient statistic.
Grouped choices, complementary transitions and exact weighted-graph canonization.
"""
from collections import Counter
from functools import cache
from itertools import groupby, product, permutations
from math import comb
import csv, sys, time

# State is (multiplicities, flattened square distance matrix on distinct rows).
# A zero distance merges equal rows; all other distances are positive.
@cache
def canon(weights,flat):
    k=len(weights)
    if k<=1:return weights,flat
    dd=tuple(flat[i*k:(i+1)*k] for i in range(k))
    colors=tuple(weights)
    # Equitable refinement of the weighted graph. Invariant ordering of colors.
    while True:
        sig=[(colors[i],tuple(sorted((colors[j],dd[i][j]) for j in range(k) if i!=j))) for i in range(k)]
        idx={s:i for i,s in enumerate(sorted(set(sig)))}
        nxt=tuple(idx[s] for s in sig)
        if len(set(nxt))==len(set(colors)):
            colors=nxt;break
        colors=nxt
    groups=[tuple(g) for _,g in groupby(sorted(range(k),key=colors.__getitem__),key=colors.__getitem__)]
    # For k small, refinement normally separates all vertices. Avoid factorial
    # in fully symmetric cells: swaps of true weighted twins are automorphisms.
    options=[]
    for g in groups:
        if len(g)<=1:options.append((g,));continue
        i=g[0]
        if all(weights[i]==weights[j] and all(dd[i][l]==dd[j][l] for l in range(k) if l not in (i,j)) for j in g[1:]):
            options.append((g,))
        else:options.append(tuple(permutations(g)))
    best=None
    for parts in product(*options):
        p=tuple(x for g in parts for x in g)
        q=(tuple(weights[i] for i in p),tuple(dd[i][j] for i in p for j in p))
        if best is None or q<best:best=q
    return best


def graph_counts(n, stats=False):
    E=comb(n,2);T=comb(n,3);stride=T+1;width=E+1
    states=Counter();transitions=0
    @cache
    def partial(weights,flat):
        nonlocal transitions
        b=sum(weights);k=len(weights);states[b]+=1
        if b<=1:return 1
        c=n-b;dd=tuple(flat[i*k:(i+1)*k] for i in range(k))
        a=min(range(k),key=lambda i:(weights[i],i))
        counts=tuple(m-(i==a) for i,m in enumerate(weights))
        choices=[]
        for i,m in enumerate(counts):
            d=dd[i][a]
            choices.append(tuple((h,h*stride+(m-h)*d+h*(c-d),comb(m,h)) for h in range(m+1)))
        total=0;maxshift=(b-1)*stride+(b-1)*c
        for sel in product(*choices):
            hs=tuple(v[0] for v in sel);co=tuple(m-h for m,h in zip(counts,hs))
            if hs>co:continue
            # Split each row class by the new binary column, then delete anchor.
            groups=tuple((i,s,m) for i,(h,l) in enumerate(zip(hs,co)) for s,m in ((0,l),(1,h)) if m)
            ws=tuple(m for i,s,m in groups)
            df=tuple(dd[i][j]+(s!=t) for i,s,m in groups for j,t,l in groups)
            state=canon(ws,df)
            shift=sum(v[1] for v in sel);mult=1
            for v in sel:mult*=v[2]
            val=partial(*state)*mult
            total+=val<<(width*shift)
            if hs!=co:total+=val<<(width*(maxshift-shift))
            transitions+=1
        return total
    packed=partial((n,),(0,));mask=(1<<width)-1;out={}
    for e in range(E+1):
        for t in range(T+1):
            v=packed&mask
            if v:out[e,t]=v
            packed>>=width
    assert not packed and sum(out.values())==1<<E
    if stats:print('states',dict(sorted(states.items())),'total',sum(states.values()),'transitions',transitions,'canonical',canon.cache_info(),file=sys.stderr)
    partial.cache_clear();canon.cache_clear();return out
if __name__=='__main__':
    n=int(sys.argv[1]);start=time.perf_counter();out=graph_counts(n,True);print('elapsed',time.perf_counter()-start,file=sys.stderr)
    w=csv.writer(sys.stdout);w.writerow(['edges','odd_triples','labelled_graphs']);w.writerows((e,t,v) for (e,t),v in out.items())
