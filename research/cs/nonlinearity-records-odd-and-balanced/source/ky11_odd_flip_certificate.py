#!/usr/bin/env python3
"""Exact certificate: none of the 3 KY9+bent2 lifts can improve with <=15 odd flips.
Python standard library only. Source seed truth tables: Kavut and Yucel,
arXiv:0808.0684, p. 9, hexadecimal truth tables with x0 least significant.
"""
from itertools import combinations, product

SEEDS = [
    "68B7EF2DA03B0D3EA00DB6A96DD99AEAFDB9C842B6D5DC8C4526CE0DD29020DB"
    "B75FE3314568344E73688FF0CB2482E065231869E1AA4583765CC491F8A8DB12",
    "125425D30A398F36508C06817BEE122E250D973314F976AED58A3EA9120DA4FE"
    "0E4D4575C42DD0426365EBA7FC5F45BE9B2F336981B5E1863618F49474F6FE00",
    "3740B6A118A1E19642A85E2B7E2F3C3CB65FA0D95EC9DB1EA92BDB3666185AE0"
    "087F5FE6E0757106A12FC918754C40E8A1BCCB7A714032A8961456E066E8A801",
]
# Each coefficient is used on every DISTINCT point of its orbit.
# All nonzero rows correspond to old Walsh peaks.
CERTS = [
    (280, [(7,28),(10,17),(11,27),(23,21),(33,28),(37,10),(51,40),(63,2),
           (76,29),(98,42),(115,6),(122,13),(149,16),(151,20),(219,1),
           (253,18),(367,8)]),
    (1056, [(15,32),(19,121),(21,48),(23,69),(31,65),(33,54),(55,86),
            (73,3),(75,116),(84,96),(85,62),(126,63),(175,30),(245,78),
            (253,27),(255,22),(367,48)]),
    (2720, [(4,160),(7,48),(27,134),(29,65),(36,210),(39,111),(43,250),
            (46,132),(53,41),(59,135),(60,42),(63,80),(73,280),(74,409),
            (93,164),(111,206),(173,232),(179,9),(239,203),(245,474),
            (253,157),(254,1),(295,159),(302,353),(303,346),(309,95),
            (317,57),(375,44),(382,123)])
]

def ch(u, x):
    return (-1)**((u & x).bit_count() % 2)

def rot(x):
    return ((x << 3) | (x >> 6)) & 511

def rev(x):
    return int(f"{x:09b}"[::-1], 2)

def orbit(x, reflect):
    o = {x, rot(x), rot(rot(x))}
    if reflect:
        o |= {rev(v) for v in o}
    return o

def exact_verify(i):
    h = SEEDS[i]
    assert len(h) == 128
    f = [1 - 2*int(bit) for bit in f"{int(h,16):0512b}"]
    # Independent direct evaluation, not the FWHT that generated the certificate.
    W = [sum(f[x]*ch(u,x) for x in range(512)) for u in range(512)]
    assert max(map(abs,W)) == 28
    peaks = [u for u in range(512) if abs(W[u]) == 28]
    assert len(peaks) == 210
    assert all(any(f[x]*ch(u,x)*(1 if W[u]>0 else -1)<0 for u in peaks)
               for x in range(512))
    scale, coef = CERTS[i]
    weights = {}
    for u, w in coef:
        assert w > 0
        for v in orbit(u,i<2):
            assert v in peaks and v not in weights
            weights[v] = w
    Y = sum(weights.values())
    assert Y == 5*scale
    # Signed good/bad matrix. A flip x in ANY bent block has value d_x(u).
    d = {u: [f[x]*ch(u,x)*(1 if W[u]>0 else -1) for x in range(512)]
         for u in peaks}
    score = [sum(weights[u]*d[u][x] for u in weights) for x in range(512)]
    assert max(score) == scale  # all integer checks
    tight = [x for x in range(512) if score[x] == scale]
    # At r=15, each of three odd blocks must have exactly five distinct
    # tight points and exactly two bad flips at EVERY positive-weight peak.
    # Pack each bad bitmap into base-8 digits; five-term sums cannot carry.
    U = sorted(weights)
    packed = {x: sum((d[u][x]<0) << (3*k) for k,u in enumerate(U)) for x in tight}
    target = sum(2 << (3*k) for k in range(len(U)))
    pairs = {}
    for a,b in combinations(tight,2):
        pairs.setdefault(packed[a]+packed[b], []).append((a,b))
    hits = 0
    raw_hits = 0
    triples = 0
    for a,b,c in combinations(tight,3):
        triples += 1
        for x,y in pairs.get(target-packed[a]-packed[b]-packed[c],[]):
            z = {a,b,c,x,y}
            if len(z)==5:
                raw_hits += 1
                if all(sum(d[u][v] for v in z)>=1 for u in peaks):
                    hits += 1
    assert hits == 0
    print(f"seed {i+1}: 210 peaks; Y={Y}, M={scale}; tight={len(tight)}, "
          f"positive_rows={len(U)}, pairs={len(tight)*(len(tight)-1)//2}, "
          f"triple_tests={triples}, raw_hits={raw_hits}, valid_hits={hits}")

def abstract_small_check():
    # With <=2 modified bent blocks, take the two unchanged peak
    # coefficients and choose two Hadamard rows aligning those coefficients
    # but cancelling both others. Max >=56 regardless of sign wrap.
    b = (1,1,1,-1)
    H = [[ch(v,y) for y in range(4)] for v in range(4)]
    for fixed in combinations(range(4),2):
        mov = set(range(4)) - set(fixed)
        assert any(all(s1*H[v][j]==s2*H[w][j]==b[j] for j in fixed)
                   and all(s1*H[v][j]==-s2*H[w][j] for j in mov)
                   for v,w in combinations(range(4),2)
                   for s1,s2 in product((-1,1),repeat=2))
    # Exhaustively verify parity reasoning at dual tight D=3:
    # d_y integer <=1, sum3, parity agreement with flip count.
    assert [a for a in product(range(-15,2),repeat=4) if sum(a)==3] == [
        (0,1,1,1),(1,0,1,1),(1,1,0,1),(1,1,1,0)]

if __name__ == "__main__":
    abstract_small_check()
    for i in range(3):
        exact_verify(i)
    print("PASS: no odd correction with <=15 flips improves any published KY9+bent2 lift.")
