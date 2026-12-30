"""Literal checks on the two counterexamples and exact completion tests."""

from itertools import product, combinations
from collections import Counter
from pathlib import Path


def d(x, y):
    return sum(a != b for a, b in zip(x, y))


W = list(product(range(3), repeat=5))
P = list(product((1, 2), repeat=2))
N = [
    [(sum(1 << j for j, y in enumerate(W) if d(x, y) >= 3 - k)) for x in W]
    for k in range(3)
]
D = [[d(x, y) for y in P] for x in P]


def bound(mask):
    # Cover vertices by subsets of diameter <= 2.
    count = 0
    while mask:
        s = mask
        while s:
            b = s & -s
            mask ^= b
            s &= mask & ~N[0][b.bit_length() - 1]
        count += 1
    return count


def complete(domains, goal):
    global nodes
    nodes += 1
    if goal <= 0:
        return True
    caps = [bound(v) for v in domains]
    if sum(caps) < goal:
        return False
    i = max(range(4), key=lambda j: caps[j])
    v = domains[i]
    # Split on the vertex that rules out the most alternatives.
    j = min(
        (j for j in range(243) if (v >> j) & 1),
        key=lambda j: sum((domains[k] & N[D[i][k]][j]).bit_count() for k in range(4)),
    )
    return complete(
        [a & N[D[i][k]][j] for k, a in enumerate(domains)], goal - 1
    ) or complete([a ^ (1 << j) if k == i else a for k, a in enumerate(domains)], goal)


for k in (0, 1):
    C = [
        tuple(map(int, x))
        for x in (Path(__file__).parent / f"cross{k}.txt").read_text().splitlines()
    ]
    assert len(C) == 57 - k and min(d(x, y) for x, y in combinations(C, 2)) == 3
    for i in range(2):
        S = [x for x in C if not x[i]]
        assert len(S) == 34
        big = [
            (a, b, u, r)
            for a, b in combinations(set(range(7)) - {i}, 2)
            for u, r in Counter((x[a], x[b]) for x in S).items()
            if r > 4
        ]
        assert len(big) == 1 and big[0][-1] == 5
        print(k, i, big)
    assert all(not x[0] or not x[1] for x in C)
    H = [
        sum(1 << j for j, x in enumerate(W) if all(d(p + x, y) >= 3 for y in C))
        for p in P
    ]
    print(
        "domain sizes",
        [v.bit_count() for v in H],
        "greedy bounds",
        list(map(bound, H)),
        flush=True,
    )
    nodes = 0
    hit = complete(H, 100 - len(C))
    print("100 with these two sections fixed", hit, nodes, flush=True)
    assert not hit
