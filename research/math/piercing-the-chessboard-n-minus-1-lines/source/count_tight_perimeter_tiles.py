"""Tight D=2n branch: paired reflected dominoes and at most one outward
extra endpoint. This is an over-approximation of actual lines; exact cover
of perimeter with four 5-cell tiles would be necessary, not sufficient.
"""
import sys
from functools import lru_cache
def solve(n,maxnodes=200000):
    N=n-1;L=4*N;full=(1<<L)-1
    tiles=[]
    inv=[[] for _ in range(L)]
    for c in [0,N,2*N,3*N]:
        for d in range(1,N):
            base={ (c+e*t)%L for e in (-1,1) for t in (d,d+1)}
            assert len(base)==4
            for extra in ([0,-1,1] if d<N-1 else [0]):
                cells=base|({(c+extra*(d+2))%L} if extra else set())
                assert len(cells)==4+bool(extra)
                m=sum(1<<i for i in cells);idx=len(tiles);tiles.append((m,c,d,extra))
                for i in cells:inv[i].append(idx)
    nodes=0
    @lru_cache(None)
    def rec(free,k):
        nonlocal nodes
        nodes+=1
        if nodes>maxnodes:raise TimeoutError
        if not free:return int(k==0)
        if free.bit_count()<5*k or (free.bit_count()-k)%4:return 0
        can=[]
        # First require any free single cell with minimal compatible options.
        f=free
        while f:
            b=f&-f;f-=b;i=b.bit_length()-1
            options=[j for j in inv[i] if tiles[j][0]&free==tiles[j][0] and (k or not tiles[j][3])]
            if not options:return 0
            if not can or len(options)<len(can):can=options
            if len(can)==1:break
        return sum(rec(free^tiles[j][0],k-bool(tiles[j][3])) for j in can)
    try:r=rec(full,4)
    except TimeoutError:return 'UNKNOWN',nodes
    return r,nodes
for n in map(int,sys.argv[1:]):print(n,solve(n),flush=True)
