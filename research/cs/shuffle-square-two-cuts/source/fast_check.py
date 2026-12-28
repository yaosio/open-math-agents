"""Independent exact verifier of PythonProgrammer77's bounded-run certificates.

Same certificate format, but graph-incidence inverse by leaf stripping,
bitset edge tests, and shared-cone cached row checks. No floating point.
"""
import base64,itertools,json,lzma,sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from math import gcd
if not __debug__:raise RuntimeError("Assertions required")
stats=Counter()

def dot(a,b):
    n=len(a)
    assert len(b)==n
    if n==7:
        return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]+a[4]*b[4]+a[5]*b[5]+a[6]*b[6]
    if n==6:
        return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]+a[4]*b[4]+a[5]*b[5]
    return sum(x*y for x,y in zip(a,b))

def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(k,a):return tuple(k*x for x in a)

@lru_cache(None)
def degree_inverse(edges):
    """2M^-1 from exact symbolic degree elimination on an odd unicycle.
    Each edge (u,v) carries a nonnegative integer weight; loops count twice.
    Assert BOTH inverse identities and row parity, so no trust in construction.
    """
    n=len(edges)
    assert all(0<=u<=v<n for u,v in edges)
    adj=[set() for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].add(i);adj[v].add(i)
    residual=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    out=[None]*n
    degree=lambda v:sum((2 if edges[i][0]==edges[i][1] else 1) for i in adj[v])
    leaves=[v for v in range(n) if degree(v)==1]
    while leaves:
        v=leaves.pop()
        if degree(v)!=1:continue
        i=next(iter(adj[v]));u,w=edges[i];other=(w if u==v else u)
        assert other!=v
        out[i]=mul(2,residual[v])
        residual[other]=sub(residual[other],residual[v])
        adj[v].remove(i);adj[other].remove(i)
        if degree(other)==1:leaves.append(other)
    # Cyclic core: every active node has degree two, can include one loop.
    # Invalid inputs are rejected even if the symbolic construction fails.
    remaining={i for i,row in enumerate(out) if row is None}
    while remaining:
        start=min(remaining);u,v=edges[start]
        if u==v:
            assert adj[u]=={start}
            out[start]=residual[u]
            remaining.remove(start)
            continue
        cycle=[start];vertices=[u,v];prev=start;current=v
        while current!=u:
            assert degree(current)==2
            e=next(i for i in adj[current] if i!=prev)
            a,b=edges[e];nextv=b if a==current else a
            assert e not in cycle
            cycle.append(e);vertices.append(nextv);prev=e;current=nextv
        assert len(cycle)%2==1
        # Starting weight y0=2u0. y_i=2R_vi-y_{i-1}.
        # Last edge has +y0, so equation y_last+y0=2R_u yields y0.
        z=tuple(0 for _ in range(n))
        for vv in vertices[1:-1]:z=sub(mul(2,residual[vv]),z)
        first=tuple((2*a-b)//2 for a,b in zip(residual[u],z))
        out[cycle[0]]=first
        last=first
        for e,vv in zip(cycle[1:],vertices[1:-1]):
            last=sub(mul(2,residual[vv]),last)
            out[e]=last
        remaining.difference_update(cycle)
    out=tuple(out)
    assert all(row is not None for row in out)
    # D*M = 2I and M*D = 2I, independently checked.
    for i,row in enumerate(out):
        assert all(row[u]+row[v]==2*(i==j) for j,(u,v) in enumerate(edges))
        assert all((c-row[0])%2==0 for c in row)
    for i in range(n):
        assert all(sum((int(u==i)+int(v==i))*out[e][j] for e,(u,v) in enumerate(edges))==2*(i==j)
                   for j in range(n))
    stats['inverse systems']+=1
    return out

def cones(m):
    ans=set()
    for steps in itertools.product((0,1),repeat=m-1):
        a,b=0,sum(steps);rays=[]
        for step in (*steps,None):
            assert 0<=a<=b<m
            rays.append(tuple((k==a)+(k==b) for k in range(m)))
            if step==1:a+=1
            elif step==0:b+=1
        assert a==sum(steps) and b==m-1
        ans.add(tuple(sorted(rays)))
    return sorted(ans)

def edge_repr(columns):
    out=[]
    for col in columns:
        assert all(x in (0,1,2) for x in col) and sum(col)==2
        a=[i for i,x in enumerate(col) for _ in range(x)]
        out.append(tuple(a))
    return tuple(out)

class Cone:
    __slots__=('rays','row_cache')
    def __init__(self,rays):
        self.rays=rays
        self.row_cache={}
    def nonnegative(self,row):
        v=self.row_cache.get(row)
        if v is None:
            v=all(dot(row,r)>=0 for r,_ in self.rays)
            self.row_cache[row]=v
            stats['new row checks']+=1
        else:stats['reused row checks']+=1
        return v
    def cut(self,f,depth):
        rays=self.rays
        label=1<<(len(f)+depth)
        pos=[];neg=[];zero=[]
        # Build inverted bitsets, one bit for every ray satisfying each constraint.
        index={}
        for k,(v,t) in enumerate(rays):
            bit=1<<k;rem=t
            while rem:
                lo=rem&-rem;rem^=lo
                index[lo]=index.get(lo,0)|bit
            a=dot(v,f)
            if a>0:pos.append((v,t,a,k))
            elif a<0:neg.append((v,t,-a,k))
            else:zero.append((v,t|label))
        assert pos and neg
        # The common face equals the intersection of the exactly active constraints.
        # It contains precisely two extreme rays iff the crossing pair spans an edge.
        faces={}
        for v,i,a,vi in pos:
            for w,j,b,wj in neg:
                common=i&j
                face=faces.get(common)
                if face is None:
                    rem=common;face=(1<<len(rays))-1
                    while rem:
                        lo=rem&-rem;rem^=lo
                        face &= index[lo]
                        if face.bit_count()==2:break
                    faces[common]=face
                stats['edge queries']+=1
                if face != ((1<<vi)|(1<<wj)):continue
                u=tuple(b*x+a*y for x,y in zip(v,w));d=gcd(*u)
                zero.append((tuple(x//d for x in u),common|label))
        return tuple(Cone(tuple(zero+[(v,t) for v,t,_,_ in group])) for group in (pos,neg))

def initial(basis):
    assert len(basis)==len(basis[0]);degree_inverse(edge_repr(basis))
    return Cone(tuple((v,((1<<len(basis))-1)^(1<<i)) for i,v in enumerate(basis)))

@lru_cache(65536)
def trace_system(n,leaf):
    assert len(leaf)==3+2*n and all(type(t) is int for t in leaf)
    a,b,order=leaf[:3]
    assert 0<=a<=b<n and 0<=order<3
    A=list(range(a+1));B=list(range(a,b+1));C=list(range(b,n))
    seq=(A+C+B,B+A+C,C+B+A)[order]
    p,q=leaf[3::2],leaf[4::2]
    assert p==tuple(sorted(p)) and q==tuple(sorted(q))
    edges=[[],[]]
    for i,j in zip(p,q):
        assert 0<=i<=j<n+2
        x,y=seq[i],seq[j]
        assert x%2==y%2
        edges[x%2].append(tuple(sorted((x//2,y//2))))
    assert len(edges[0])==(n+1)//2 and len(edges[1])==n//2
    return tuple(degree_inverse(tuple(sorted(e))) for e in edges)

def visit(n,c0,c1,node,depth=0):
    assert type(node) is list
    if len(node)!=4:
        stats['leaves']+=1;stats['max depth']=max(stats['max depth'],depth)
        b0,b1=trace_system(n,tuple(node))
        assert all(c0.nonnegative(row) for row in b0)
        assert all(c1.nonnegative(row) for row in b1)
        return
    c,f,plus,minus=node
    assert type(c) is int and c in (0,1) and len(f)==(n+1-c)//2
    assert all(type(t) is int and -1<=t<=1 for t in f)
    if c==0:
        a,b=c0.cut(f,depth)
        visit(n,a,c1,plus,depth+1);visit(n,b,c1,minus,depth+1)
    else:
        a,b=c1.cut(f,depth)
        visit(n,c0,a,plus,depth+1);visit(n,c0,b,minus,depth+1)

def read_file(name):
    raw=Path(name).read_bytes()
    if name.endswith('.b64'):raw=lzma.decompress(base64.b64decode(raw))
    return json.loads(raw)

def verify(n,records):
    cells=list(itertools.product(cones((n+1)//2),cones(n//2)))
    pending=set(cells)
    stats.clear()
    for k,tree in records:
        assert type(k) is int and 0<=k<len(cells)
        pair=cells[k]
        pending.remove(pair)
        rev=tuple(tuple(sorted(v[::-1] for v in rays)) for rays in pair)
        pending.discard(rev if n%2 else rev[::-1])
        visit(n,*(initial(b) for b in pair),tree)
    assert not pending
    print(f"{n} runs, {len(cells)} cells, {len(records)} reps, {stats['leaves']} leaves, depth {stats['max depth']}. Verified.")
    print(dict(stats),flush=True)

if __name__=='__main__':
    for name in sys.argv[1:]:verify(*read_file(name))
