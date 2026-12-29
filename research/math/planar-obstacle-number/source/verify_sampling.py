"""Independent midpoint+polygon winding verification and same-instance benchmark."""
from faces import Arrangement,sub,add,scale,inter,cross,F
from itertools import combinations
from random import Random
from time import perf_counter

def winding(g,cyc,p):
    w=0
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        a,b=g.vert[i],g.vert[j]
        c=cross(sub(b,a),sub(p,a))
        assert not(c==0 and min(a[0],b[0])<=p[0]<=max(a[0],b[0]) and min(a[1],b[1])<=p[1]<=max(a[1],b[1]))
        if a[1]<=p[1]<b[1] and c>0:w+=1
        elif b[1]<=p[1]<a[1] and c<0:w-=1
    return w
def naive(g,u,v):
    a,b=g.P[u],g.P[v];ray=sub(b,a);T={F(0),F(1)}
    for x,y in g.edges:
        if len({u,v,x,y})<4:continue
        q=inter(a,b,g.P[x],g.P[y])
        if q and 0<q[0]<1 and 0<q[1]<1:T.add(q[0])
    T=sorted(T);fs=set()
    for x,y in zip(T,T[1:]):
        p=add(a,scale(ray,(x+y)/2))
        ids=[i for i,c in enumerate(g.cycles) if i!=g.outer and winding(g,c,p)]
        assert len(ids)<=1
        fs.add(ids[0] if ids else g.outer)
    return fs
def run(P,E):
    g=Arrangement(P,E);t=perf_counter();a=g.incidence();fast=perf_counter()-t
    t=perf_counter();b={uv:naive(g,*uv) for uv in a};old=perf_counter()-t
    assert a==b
    return len(g.cycles),len(a),fast,old
rng=Random(20261229)
for n in (5,6,7,8,9):
    for r in range(4):
        P=[(i,i*i) for i in range(n)]
        E=[(i,i+1) for i in range(n-1)]+[(i,j) for i,j in combinations(range(n),2) if rng.random()<.35]
        run(P,E)
print('20 random connected convex drawings matched exact midpoint winding replay.',flush=True)
for n in (6,10,14):
    P=[(i,i*i) for i in range(n+2)];E=[(i,j) for i in (0,1) for j in range(2,n+2)]
    f,r,fast,old=run(P,E)
    print(f'K2,{n} convex: faces={f}, nonedges={r}, wedge={fast:.6f}s naive={old:.6f}s speedup={old/fast:.2f}x',flush=True)
