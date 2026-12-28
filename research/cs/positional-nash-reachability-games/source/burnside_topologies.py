#!/usr/bin/env python3
"""Independent exact count of rooted loopless binary digraphs with no edges to root and all vertices reachable.
Burnside over the nonroot permutation conjugacy classes. Does not enumerate digraphs or apply dominator pruning.
"""
import math, collections, functools, sys

def partitions(n, lo=1):
    if n == 0:
        yield ()
    else:
        for i in range(lo,n+1):
            for p in partitions(n-i,i): yield (i,)+p

def count_fixed(parts):
    # orbit 0 is root; parts describes the remaining orbits of a representative permutation.
    lens=(1,)+parts
    k=len(lens); full=(1<<k)-1
    # Invariant unordered destination pair for source i under g^lens[i].
    @functools.cache
    def opts(i,S):
        fix=0; two=0
        for j,L in enumerate(lens):
            if j==0 or not S>>j&1: continue # root cannot be a destination
            d=math.gcd(L,lens[i]); q=L//d
            if q==1: fix+=d-(i==j) # source cannot be destination
            elif q==2: two+=d
        return fix*(fix-1)//2+two
    @functools.cache
    def all_graphs(S):
        return math.prod(opts(i,S) for i in range(k) if S>>i&1)
    @functools.cache
    def connected(S):
        ans=all_graphs(S)
        tails=S^1; sub=tails
        while sub:
            sub=(sub-1)&tails
            R=sub|1
            if R==S: continue
            ans-=connected(R)*math.prod(opts(i,S) for i in range(k) if S>>i&1 and not R>>i&1)
        return ans
    return connected(full)

def burnside(n):
    f=math.factorial(n-1); total=0
    for p in partitions(n-1):
        cnt=collections.Counter(p)
        z=math.prod(L**m*math.factorial(m) for L,m in cnt.items())
        total+=f//z*count_fixed(p)
    assert total%f==0
    return total//f

if __name__=='__main__':
    for n in range(3,int(sys.argv[1] if len(sys.argv)>1 else 11)+1): print(n,burnside(n))
