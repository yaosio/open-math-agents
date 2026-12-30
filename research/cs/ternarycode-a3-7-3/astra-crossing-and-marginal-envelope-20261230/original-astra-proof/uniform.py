import itertools as I, collections

W = list(I.product(range(3), repeat=4))


def d(x, y):
    return sum(i != j for i, j in zip(W[x], W[y]))


M = [{j for j in range(81) if d(i, j) >= 3} for i in range(81)]
R = [{j for j in range(81) if d(i, j) >= 2} for i in range(81)]


def codes(U, n, mask=0):
    if n == 0:
        yield ()
        return
    while len(U) >= n:
        i = U.pop()
        for B in codes(U & M[i], n - 1):
            yield (i,) + B


G = [
    bytes(sum(3 ** (3 - i) * q[i][x[p[i]]] for i in range(4)) for x in W)
    for p in I.permutations(range(4))
    for q in I.product(I.permutations(range(3)), repeat=4)
]
L = list(codes(set(range(81)), 4))
print(len(L), flush=True)
w = [sum(16 ** (3 * i + x[i]) for i in range(4)) for x in W]
T = sum(4 * 16**i for i in range(12))
by = collections.defaultdict(list)
for x in L:
    by[sum(w[i] for i in x)].append(x)
seen = set()
open("Ugood", "w").close()
for A in L:
    if tuple(sorted(A)) in seen:
        continue
    seen.update(tuple(sorted(g[i] for i in A)) for g in G)
    V = set.intersection(*(R[i] for i in A))
    n = 0
    with open("Ugood", "a") as out:
        for B in codes(V.copy(), 4):
            for C in by[T - sum(w[i] for i in A + B)]:
                if sorted(C) < sorted(B) or not all(
                    x in V and all(x in R[y] for y in B) for x in C
                ):
                    continue
                n += 1
                print(*A, *(i + 81 for i in B), *(i + 162 for i in C), file=out)
    print(A, n, flush=True)
