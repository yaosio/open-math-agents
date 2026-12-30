from itertools import permutations, product, combinations
from collections import Counter, defaultdict

W = list(product(range(3), repeat=6))


def d(x, y):
    return sum(a != b for a, b in zip(x, y))


def canon(A):
    A = [W[i] for i in A]
    sig = lambda x: tuple(sorted(d(x, y) for y in A))
    ss = {x: sig(x) for x in A}
    best = None
    for x in A:
        if ss[x] != min(ss.values()):
            continue
        syms = []
        for i in range(6):
            m = [tuple(sorted(ss[y] for y in A if y[i] == a)) for a in range(3)]
            z = sorted((a for a in range(3) if a != x[i]), key=m.__getitem__)
            syms.append(
                (
                    (m[x[i]], m[z[0]], m[z[1]]),
                    [(x[i], *z)] + ([(x[i], *z[::-1])] if m[z[0]] == m[z[1]] else []),
                )
            )
        groups = defaultdict(list)
        for i, (c, _) in enumerate(syms):
            groups[c].append(i)
        for order in product(*(permutations(groups[g]) for g in sorted(groups))):
            p = sum(order, ())
            for maps in product(*(b for _, b in syms)):
                key = tuple(sorted(tuple(maps[i].index(y[i]) for i in p) for y in A))
                if best == None or key < best:
                    best = key
    return best


import sys

seen = set()
size = int(sys.argv[1])
for l in sys.stdin:
    A = list(map(int, l.split()))
    assert (
        len(A) == len(set(A)) == size
        and min(d(W[i], W[j]) for i, j in combinations(A, 2)) >= 3
    )
    pairs = [
        Counter((W[x][i], W[x][j]) for x in A) for i, j in combinations(range(6), 2)
    ]
    if size == 36:
        assert any(len(c) < 9 for c in pairs)
    if size == 34:
        assert sum(max(0, v - 4) for c in pairs for v in c.values()) <= int(sys.argv[2])
    key = canon(A)
    if key not in seen:
        print(*A)
        seen.add(key)
