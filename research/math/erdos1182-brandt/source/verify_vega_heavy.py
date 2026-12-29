"""Independent exact replay of the large-order Vega compression certificates.

Uses only Python standard library. Constructs the defining edges explicitly,
reconstructs the necessary inequalities, and checks every rational Farkas
certificate and completeness of the capped-gap patterns.
"""
import itertools as it
import json
import sys
from fractions import Fraction as F
from pathlib import Path

TAU=F(63,500)

def patterns():
    result=set()
    for mu,nu in it.product((0,1),repeat=2):
        # Up to five distinct marked positions. Gaps in compressed positions
        # are 1 or 2; at least one expandable gap can represent k>=9.
        for gaps_n in range(1,5):
            for gaps in it.product((1,2),repeat=gaps_n):
                anchors=tuple(it.accumulate((0,)+gaps));last=anchors[-1];k=last+1
                if k<9 and 2 not in gaps:continue
                for r,g,b in it.product(anchors,repeat=3):
                    if set(anchors)!={0,last,r,g,b}:continue
                    if b==last or (nu and g==last):continue
                    if not b<=g<=r<=b+1:continue
                    result.add((mu,nu,k,(r,g,b)))
    return result

def rows(mu,nu,k,h):
    V=list(range(3*k-1))
    if nu:V.remove(2*k-1)
    V+=list('abcuvwx')+([] if mu else ['y'])
    ix={v:i for i,v in enumerate(V)};n=len(V)
    def vs(xs):return frozenset(t for t in xs if t in ix)
    groups=[vs(range(j*k,(j+1)*k)) for j in range(3)]
    pair=[vs([a,b]) for a,b in zip('abc','uvw')]
    heavy=[h[j]+j*k for j in range(3)]
    H=vs(heavy);anchors=set(h)|{0,k-1}
    edges=set()
    def edge(a,b):
        if a in ix and b in ix:edges.add(frozenset([a,b]))
    for a in range(3*k-1):
        for diff in range(k,2*k):edge(a,(a+diff)%(3*k-1))
        edge(a,'abc'[a//k]);edge(a,'uvw'[a//k])
    hexagon='avcubw'
    for j in range(6):edge(hexagon[j],hexagon[(j+1)%6])
    for a in 'abc':edge('x',a)
    for a in 'uvw':edge('y',a)
    edge('x','y')
    N={a:vs(b for b in V if frozenset([a,b]) in edges) for a in V}
    def vec(S):return tuple(int(v in S) for v in V)
    def add(*vectors):return tuple(sum(v[i] for v in vectors) for i in range(n))
    def scale(c,v):return tuple(c*x for x in v)
    out=[]
    def le(a,b):out.append((tuple(a),F(b)))
    for a in V:le(scale(-1,vec(N[a])),-F(1,3))
    for S in groups:le(vec(S),TAU)
    for a in 'abcuvw':le(vec(vs(a)),TAU)
    z=vec(vs('xy'));le(z,3*TAU/23)
    for j in range(3):
        hv=vec(vs([heavy[j]]));res=add(vec(groups[j]),scale(-1,hv))
        le(add(scale(-1,hv),scale(-1,z)),-(F(1,3)-2*TAU))
        for side in ('abc','uvw'):
            le(add(res,vec(vs(side[i] for i in range(3) if i!=j))),2*TAU)
        le(add(vec(groups[j]),scale(-2,hv)),0)
    L=[]
    for a in V:
        col=a//k if isinstance(a,int) else None
        if col!=1 or a%k in anchors:L.append((N[a],col))
    for i in range(3):
        for j in range(3):
            if i!=j:L.append((pair[i]|groups[j],i))
    L.extend([(vs('abcy'),None),(vs('uvwx'),None)])
    for S,i in L:
        assert all(frozenset([a,b]) not in edges for a,b in it.combinations(S,2))
        le(vec(S),F(1,2))
        if i is not None:
            for j in range(3):
                if j!=i and heavy[j] in S:
                    for a in 'abc'[j]+'uvw'[j]:le(vec(S|N[a]),F(1,2))
    LL=sorted({S for S,i in L},key=lambda S:tuple(sorted(ix[v] for v in S)))
    for S,T in it.combinations(LL,2):
        if len(S&T&H)>=2:le(vec(S|T),F(1,2))
    return n,out

def verify(path):
    expected=patterns();seen=set();margins=[];sizes=[]
    for cert in json.loads(Path(path).read_text()):
        key=cert['mu'],cert['nu'],cert['k'],tuple(cert['h'])
        assert key in expected and key not in seen;seen.add(key)
        n,A=rows(*key)
        y={i:F(c) for i,c in cert['y']};z=F(cert['z']);assert len(y)==len(cert['y'])
        assert all(0<=i<len(A) and c>=0 for i,c in y.items())
        assert all(sum(c*A[i][0][j] for i,c in y.items())+z>=0 for j in range(n))
        rhs=sum(c*A[i][1] for i,c in y.items())+z
        assert rhs==F(cert['rhs']) and rhs<0
        margins.append(-rhs);sizes.append(len(y))
    assert seen==expected
    print('INDEPENDENT EXACT PASS',len(seen),'patterns; minimum gap',min(margins),'; rows',min(sizes),'to',max(sizes))

if __name__=='__main__':verify(sys.argv[1])
