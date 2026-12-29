#!/usr/bin/env python3
"""Independent group generation and exact expansion of PSL block certificates."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys,time
N=10
I=tuple(range(N))
def comp(p,q):return tuple(p[q[i]] for i in range(N))
def inv(p):return tuple(p.index(i) for i in range(N))
def conjugate(g,gi,p):return tuple(g[p[gi[i]]] for i in range(N))
def a(x,y):return ((x%3+y%3)%3)+3*((x//3+y//3)%3)
def m(x,y):
    # Independently evaluate (u+vi)(r+si), i²=2.
    return (x%3*y%3+2*(x//3)*(y//3))%3+3*((x%3*(y//3)+(x//3)*(y%3))%3)
def iv(x):
    assert x
    z=1
    for _ in range(7):z=m(z,x)
    assert m(z,x)==1
    return z
def generated(gens):
    G={I};q=[I]
    for p in q:
        for g in gens:
            z=comp(p,g)
            if z not in G:G.add(z);q.append(z)
    return G
def psl():
    t1=tuple(a(x,1) for x in range(9))+(9,)
    ti=tuple(a(x,3) for x in range(9))+(9,)
    w=(9,)+tuple(m(2,iv(x)) for x in range(1,9))+(0,)
    H=generated([t1,ti,w]);assert len(H)==360
    return H
def pgl():
    H=psl()
    c=next(x for x in range(1,9) if x not in {m(y,y) for y in range(1,9)})
    scale=tuple(m(c,x) for x in range(9))+(9,)
    G={comp(scale,g) for g in H}|H
    assert len(G)==720
    return G
def pgamma():
    H=psl()
    c=next(x for x in range(1,9) if x not in {m(y,y) for y in range(1,9)})
    scale=tuple(m(c,x) for x in range(9))+(9,)
    frob=tuple(m(m(x,x),x) for x in range(9))+(9,)
    G={comp(scale,g) for g in H}|H
    G|={comp(frob,g) for g in G}
    assert len(G)==1440
    return G
def code(p):
    z=0
    for x in p:z=(z<<4)|x
    return z
def check_rows(rows):
    assert len(rows)==N-1 and len(set(rows))==N-1
    for p in rows:assert sorted(p)==list(I) and all(i!=p[i] for i in I)
    for i in I:assert {p[i] for p in rows}==set(I)-{i}
def verify(filename,complete=True,group="psl"):
    H=sorted(pgl() if group=="pgl" else psl());gg=[(g,inv(g)) for g in H];seen=set();numblocks=0;orbit_sizes=Counter()
    t=time.perf_counter()
    for line in Path(filename).read_text().splitlines():
        if not line.strip() or line.startswith('#'):continue
        rows=tuple(tuple(map(int,s)) for s in line.split());check_rows(rows)
        orbit={tuple(sorted(code(conjugate(g,gi,p)) for p in rows)) for g,gi in gg}
        for B in orbit:
            assert len(B)==9
            assert all(p not in seen for p in B),("overlap",line)
            seen.update(B)
        numblocks+=len(orbit);orbit_sizes[len(orbit)]+=1
    print(f"{group.upper()} expanded {numblocks} disjoint perfect sets and {len(seen)} distinct derangements; orbit size histogram {dict(sorted(orbit_sizes.items()))}; {time.perf_counter()-t:.3f}s")
    if complete:
        d0,d1=1,0
        for n in range(2,N+1):d0,d1=d1,(n-1)*(d1+d0)
        assert len(seen)==d1==1334961
        assert numblocks==148329
        print("COMPLETE all derangements covered, every perfect set valid")
    else:print("PARTIAL ONLY")
def obstruction():
    sigma=tuple(map(int,"1054327698"));H=pgamma()
    S=sorted(g for g in H if comp(g,sigma)==comp(sigma,g))
    assert len(S)==32
    assert {g[6] for g in S}=={6,7}
    S6=[g for g in S if g[6]==6]
    assert len(S6)==16 and {g[0] for g in S6}==set(I)-{6,7}
    assert all(sum(g[i]==x for g in S6 for i in [x])==2 for x in I if x not in (6,7))
    # A discordant derangement tau maps 6 outside {6,7}.  C_S(tau) intersect S6
    # has <=2 elements. Its index in C_S(tau) is <=2, so if its S-orbit fits
    # in the eight unfilled rows it has size exactly four and swaps 6 and 7.
    Ts=set()
    for g in S:
        for h in S:
            T=generated([g,h])
            if len(T)==4 and any(p[6]!=6 for p in T):Ts.add(frozenset(T))
    assert len(Ts)==14
    hist=Counter()
    for T in Ts:
        types={}
        visited=set()
        for x in I:
            if x in visited:continue
            orb={g[x] for g in T};visited|=orb
            stab=frozenset(g for g in T if g[x]==x)
            types.setdefault((len(orb),stab),[]).append(orb)
        # All order-four groups are abelian, hence stabilizer is the same on a T-orbit.
        forced=[]
        for (l,stab),orbs in types.items():
            if l!=2 or len(orbs)!=1:continue
            q=orbs[0]
            if {sigma[x] for x in q}==q:forced.append(tuple(sorted(q)))
        assert forced,("no forced pair",T)
        hist[str(min(forced))]+=1
    print("PΓL obstruction: 14 possible order-four T, each forces a sigma transposition:",dict(hist))
    print("No S-invariant perfect set containing sigma; no PΓL-invariant full partition.")
if __name__=="__main__":
    if sys.argv[1]=="obstruction":obstruction()
    else:verify(sys.argv[1],"partial" not in sys.argv[2:],"pgl" if "pgl" in sys.argv[2:] else "psl")
