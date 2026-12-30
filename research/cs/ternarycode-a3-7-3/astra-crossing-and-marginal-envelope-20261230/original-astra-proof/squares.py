from itertools import permutations, product

W = list(product(range(3), repeat=4))


def read(s):
    it = iter(map(int, open("sq" + str(s))))
    n = next(it)
    assert next(it) == 2 and next(it) == 4
    for i in range(n):
        assert next(it) == s
        A = [set() for i in range(4)]
        for _ in range(s):
            x = next(it)
            A[x // 81].add(x % 81)
        yield A


def norm(A):
    return tuple(tuple(sorted(a)) for a in A)


sm = [
    tuple((i ^ j) if not k else ((i ^ j) % 2 * 2 + (i ^ j) // 2) for i in range(4))
    for j in range(4)
    for k in range(2)
]
P = {i for i, (a, b, c, d) in enumerate(W) if c == (a + b) % 3 and d == (a - b) % 3}
m = [
    sum(1 << j for j, y in enumerate(W) if sum(a != b for a, b in zip(x, y)) >= 3)
    for x in W
]
G = []
for p in permutations(range(4)):
    for q in product(permutations(range(3)), repeat=4):
        G.append(bytes(sum(3 ** (3 - i) * q[i][x[p[i]]] for i in range(4)) for x in W))
print("group", len(G), flush=True)
for s in (22, 21):
    out = open("s" + str(s), "wb")
    for i, A in enumerate(read(s)):
        seen = set()
        for g in G:
            B = norm([[g[x] for x in a] for a in A])
            if any(y in P for a in B for y in a):
                continue
            for f in sm:
                T = tuple(B[k] for k in f)
                if T in seen:
                    continue
                seen.add(T)
                out.write(bytes([i] + [x for a in T for x in (len(a), *a)]))
        print(s, i, len(seen), flush=True)
    out.close()

G = [g for g in G if {g[x] for x in P} == P]
assert len(G) == 432
idx = 0
out = open("reps", "w")
for s in (22, 21):
    data = open("s" + str(s), "rb").read()
    seen = set()
    for j in range(0, len(data), s + 5):
        b = data[j : j + s + 5]
        if b not in seen:
            print(idx, file=out)
            it = iter(b[1:])
            A = [bytes(next(it) for _ in range(next(it))) for k in range(4)]
            for g in G:
                B = [bytes([len(a)] + sorted(g[x] for x in a)) for a in A]
                for f in sm:
                    seen.add(b[:1] + b"".join(B[k] for k in f))
        idx += 1
    assert len(seen) == len(data) // (s + 5)
out.close()
assert idx == 677376 and len(open("reps").readlines()) == 197
