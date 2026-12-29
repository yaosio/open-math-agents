"""Exact finite response tables for two-cap K4/cube fragments.

Outer and inner ports are individually ordered by increasing neighbor label,
layer 0 then layer 1; outer port numbers 0..5, inner 6..11. Adjacent caps
produce one direct stub-stub edge per layer. Degree propagation enumerates all
two-color path covers, rejecting any internal circuit. The child environment
has >=2 of 3 majority matchings for every distinct opposite-layer minor exit.
Only these guaranteed signatures are used, not equal exits.
"""
import itertools as it
import json
from collections import defaultdict


def match(xs):
    if not xs:
        yield ()
        return
    a, *rs = xs
    for i, b in enumerate(rs):
        for s in match(rs[:i] + rs[i+1:]):
            yield ((a, b),) + s


def normalize(p):
    return tuple(sorted(tuple(sorted(e)) for e in p))


def get_signatures(G, outer, *inners):
    N = max(max(e) for e in G) + 1
    caps = [outer, *inners]
    U = [v for v in range(N) if v not in caps]
    n = len(U)
    idx = {u: i for i, u in enumerate(U)}
    adj = {u: sorted(v if u == w else w for v, w in G if u in (v, w)) for u in caps}
    E = []
    for l in range(2):
        def end(u, v):
            return idx[u] + n*l if u in idx else 2*n + 6*caps.index(u) + 3*l + adj[u].index(v)
        E += [(end(a, b), end(b, a)) for a, b in G]
    E += [(i, i+n) for i in range(n)]
    inc = [[j for j, e in enumerate(E) if v in e] for v in range(2*n)]
    assert all(len(q) == 4 for q in inc)

    def pairing(A, c):
        g = [[] for _ in range(2*n+6*len(caps))]
        for j, (u, v) in enumerate(E):
            if A[j] == c:
                g[u].append(v)
                g[v].append(u)
        seen = set()
        P = []
        for u in range(len(g)):
            if not g[u] or u in seen:
                continue
            todo = [u]
            seen.add(u)
            ends = []
            for v in todo:
                if v >= 2*n:
                    ends.append(v-2*n)
                for w in g[v]:
                    if w not in seen:
                        seen.add(w)
                        todo.append(w)
            if len(ends) != 2:
                return None
            P.append(tuple(sorted(ends)))
        return normalize(P)

    S = {}
    nodes = 0

    def rec(A):
        nonlocal nodes
        nodes += 1
        while True:
            changed = False
            best = None
            for row in inc:
                free = [j for j in row if A[j] < 0]
                need = 2-sum(A[j] == 1 for j in row)
                if not 0 <= need <= len(free):
                    return
                if free:
                    if need in (0, len(free)):
                        changed = True
                        for j in free:
                            A[j] = int(need > 0)
                    elif best is None or len(free) < len(best[0]):
                        best = (free, need)
            if not changed:
                break
        if best is None:
            for j, a in enumerate(A):
                if a < 0:
                    # Only direct stub-stub links can remain unassigned.
                    assert min(E[j]) >= 2*n
                    for c in (0, 1):
                        B = A.copy()
                        B[j] = c
                        rec(B)
                    return
            r, b = pairing(A, 1), pairing(A, 0)
            if r is not None and b is not None:
                S.setdefault((r, b), sum(v << j for j, v in enumerate(A)))
            return
        free, need = best
        for chosen in it.combinations(free, need):
            B = A.copy()
            for j in free:
                B[j] = int(j in chosen)
            rec(B)
    rec([-1]*len(E))
    return S, nodes, adj, E


def ports(P):
    return set(x for a, b in P for x in (a, b))


def glue(P, Q):
    """Compose path pairings; reject closed components, even 2-edge cycles."""
    g = defaultdict(list)
    for a, b in P+Q:
        g[a].append(b)
        g[b].append(a)
    assert all(len(g[u]) == (1 if u < 6 else 2) for u in g)
    seen = set()
    out = []
    for u in g:
        if u in seen:
            continue
        todo = [u]
        seen.add(u)
        ends = []
        for v in todo:
            if v < 6:
                ends.append(v)
            for w in g[v]:
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        if len(ends) != 2:
            return None
        out.append(tuple(sorted(ends)))
    return normalize(out)


def response(S):
    # R[outer exit unordered class][inner exit unordered class][child majority p][outer majority q] = witness
    R = defaultdict(lambda: defaultdict(lambda: defaultdict(dict)))
    for sig, mask in S.items():
        # Red is the outer minority. Layer swap permits outer exit i<j.
        ro = sorted(ports(sig[0]) & set(range(6)))
        if len(ro) != 2 or not (ro[0] < 3 <= ro[1]) or ro[0] >= ro[1]-3:
            continue
        e = (ro[0], ro[1]-3)
        bo = sorted(set(range(6))-set(ro))
        qs = list(match(bo))
        ri = sorted(x-6 for x in ports(sig[0]) & set(range(6,12)))
        if len(ri) not in (2, 4):
            continue
        minority = 0 if len(ri) == 2 else 1
        mi = ri if minority == 0 else sorted(set(range(6))-set(ri))
        if not (mi[0] < 3 <= mi[1]) or mi[0] == mi[1]-3:
            continue
        ai, aj = mi[0], mi[1]-3
        flip = ai > aj
        t = tuple(sorted((ai, aj)))
        def sw(x):
            return (x+3)%6 if flip else x
        canon_mi = sorted(map(sw, mi))
        canon_sl = sorted(set(range(6))-set(canon_mi))
        for p, pm in enumerate(match(canon_sl)):
            maj = normalize((6+sw(a), 6+sw(b)) for a,b in pm)
            minor = normalize([(6+mi[0], 6+mi[1])])
            child = [None, None]
            child[minority], child[1-minority] = minor, maj
            Q = [glue(sig[c], child[c]) for c in (0, 1)]
            if None not in Q and Q[0] == (tuple(ro),):
                q = qs.index(Q[1])
                R[e][t][p].setdefault(q, dict(mask=mask, parent=sig, child=child, output=Q,
                                             minority=minority, flip=flip))
    return R


def check(name, G, outer, inner):
    S, nodes, adj, E = get_signatures(G, outer, inner)
    R = response(S)
    ts = list(it.combinations(range(3),2))
    proofs = []
    for e in ts:
        for q0 in range(3):
            eligible = [(t, [(p, q, w) for p in range(3) for q, w in R[e][t][p].items() if q != q0]) for t in ts]
            t, L = next((t,L) for t,L in eligible if len({p for p,q,w in L}) >= 2)
            chosen = []
            for p,q,w in L:
                if not any(x['p'] == p for x in chosen):
                    chosen.append(dict(p=p, q=q, **w))
                if len(chosen) == 2:
                    break
            proofs.append(dict(outer_exit=e, forbidden_outer_q=q0, inner_exit=t, witnesses=chosen))
    print(name, 'PASS', len(S), 'signatures', nodes, 'nodes')
    return dict(name=name, edges=G, caps=[outer,inner], neighbors=adj, prism_fragment_edges=E,
                signatures=len(S), nodes=nodes, proofs=proofs)


if __name__ == '__main__':
    K4 = list(it.combinations(range(4),2))
    cube = [(i,(i+1)%4) for i in range(4)] + [(i+4,(i+1)%4+4) for i in range(4)] + [(i,i+4) for i in range(4)]
    rows = [check(*a) for a in [('K4',K4,0,1), ('cube-adj',cube,0,1),
                                ('cube-dist2',cube,0,2), ('cube-dist3',cube,0,6)]]
    # Optional explicit 72-witness certificate path. No file written by default.
    import sys
    if len(sys.argv)>1:
        with open(sys.argv[1], 'w') as f:
            json.dump(rows,f,indent=2)
