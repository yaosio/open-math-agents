"""Drop-in constraints for the hierarchical occupancy master, size 100."""
from itertools import combinations, product


def add_cuts(C, occ, *, weighted=True, published=True):
    """Call after all occ thresholds exist. No prior variable numbers are assumed.

    C.var(), C.add(*clause), C.merge_unary(left, right, cap) have the
    signatures used by append_hierarchical_moments_projection_fourier_lattice.py.
    Set published=False to use only the self-contained crossing result.
    """
    exceptional = [C.var() for _ in range(7)]
    for e, f in combinations(exceptional, 2):
        C.add(-e, -f)

    groups = [[[] for a in range(3)] for i in range(7)]
    for T in combinations(range(7), 3):
        for y in product(range(3), repeat=3):
            u = occ[T, y]
            if published:
                C.add(-u[8])
            for i, a in zip(T, y):
                groups[i][a].append(u[4:9])
                if published:
                    C.add(-occ[(i,), (a,)][35], u[0])

    for i, e in enumerate(exceptional):
        C.add(e, *(u[0] for group in groups[i] for u in group))
        for a in range(3):
            n = occ[(i,), (a,)]
            L = groups[i][a]
            assert len(L) == 135
            C.add(e, -n[33], *(u[0] for u in L))
            if weighted:
                # Compute min(5, sum over triples of max(0,t-4)).
                while len(L) > 1:
                    L = [C.merge_unary(L[j], L[j + 1], 5)
                         for j in range(0, len(L) - 1, 2)] + (L[-1:] if len(L) % 2 else [])
                for k in range(2, 6):
                    C.add(e, -n[32 + k], L[0][k - 1])
    return exceptional
