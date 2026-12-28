#!/usr/bin/env python3
"""Exact r=17 exclusion for the three published KY9+bent2 lifts.
Standard library only. Run after ky11_odd_flip_certificate.py.
"""
from functools import lru_cache
from itertools import product
from ky11_odd_flip_certificate import SEEDS, CERTS, ch, orbit

def exact_verify(i):
    h = SEEDS[i]
    f = [1-2*int(bit) for bit in f"{int(h,16):0512b}"]
    W = [sum(f[x]*ch(u,x) for x in range(512)) for u in range(512)]
    peaks = [u for u in range(512) if abs(W[u])==28]
    M, coef = CERTS[i]
    ww = {v:w for u,w in coef for v in orbit(u,i<2)}
    assert sum(ww.values()) == 5*M
    assert all(u in peaks for u in ww)
    weights = [ww.get(u,0) for u in peaks]
    limit = M//6
    budget = 2*limit
    B = [sum((f[x]*ch(u,x)*(1 if W[u]>0 else -1)<0)<<k
             for k,u in enumerate(peaks)) for x in range(512)]
    deficit = [M-sum(w*f[x]*ch(u,x)*(1 if W[u]>0 else -1)
                    for u,w in ww.items()) for x in range(512)]
    assert min(deficit) == 0
    xs = sorted([x for x in range(512) if deficit[x]<=budget],
                key=lambda x:(deficit[x],x))

    @lru_cache(maxsize=200000)
    def bad_weight(mask):
        s = 0
        while mask:
            q = mask&-mask
            mask -= q
            s += weights[q.bit_length()-1]
            if s>limit:
                return limit+1
        return s

    nodes = [0]*6
    found = []
    def rec(pos, chosen, c1, c2, c3, spent):
        r = len(chosen)
        nodes[r] += 1
        if r == 5:
            found.append(chosen)
            return
        for j in range(pos, len(xs)-(5-r)+1):
            x = xs[j]
            cost = deficit[x]
            # Sorted nonnegative costs: even the cheapest remaining
            # completion must fit; later j only makes this bound worse.
            if spent+sum(deficit[xs[k]] for k in range(j,j+5-r)) > budget:
                break
            b = B[x]
            # c1,c2,c3 are exact bitmaps of >=1, >=2, >=3 bad flips.
            # Intersecting c3 with b would create >=4, which is forbidden.
            if c3 & b:
                continue
            nc3 = c3 | (c2 & b)
            if bad_weight(nc3)>limit:
                continue
            rec(j+1, chosen+(x,), c1|b, c2|(c1&b), nc3, spent+cost)
    rec(0, (), 0, 0, 0, 0)
    assert not found
    print(f"seed {i+1}: M={M}, candidates={len(xs)}, budget={budget}, "
          f"bad_weight_limit={limit}, nodes={nodes}, survivors=0")

def check_pointwise_claims():
    cnt = 0
    for d in product(range(-5,6,2),range(-5,6,2),
                     range(-5,6,2),range(-2,3,2)):
        D = sum(d)
        if D-2*max(d)<1:
            continue
        cnt += 1
        assert min(d[:3])>=-1
        neg = sum(v<0 for v in d[:3])
        assert neg<=1
        if neg:
            assert d[3]==2 and D>=7
    print(f"pointwise (5,5,5,2) feasible correction tuples={cnt}: claims verified")

if __name__=="__main__":
    check_pointwise_claims()
    for i in range(3):
        exact_verify(i)
    print("PASS: no odd correction with 17 flips improves any published KY9+bent2 lift.")
