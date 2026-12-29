"""Exact O((n+m) log(n+m)) verification for bounded-degree 2-bend drawings.
Closed axis-aligned link endpoints; parallel intervals + orthogonal plane sweeps.
"""
from bisect import bisect_left,bisect_right
from collections import defaultdict
from dataclasses import dataclass
from time import perf_counter
from itertools import combinations
from free_bend_order import intersection,verify
from forced_ties import cubic_diagonal

class BIT:
    def __init__(self,n):self.t=[0]*(n+1)
    def add(self,i,v):
        i+=1
        while i<len(self.t):self.t[i]+=v;i+=i&-i
    def sum(self,i):
        v=0
        while i:v+=self.t[i];i-=i&-i
        return v
    def kth(self,k): # zero-based index of k-th (1-based) active segment count
        i=0;j=1<<(len(self.t).bit_length()-1)
        while j:
            if i+j<len(self.t) and self.t[i+j]<k:k-=self.t[i+j];i+=j
            j//=2
        return i

@dataclass(frozen=True)
class Link:
    edge:int; a:tuple; b:tuple; axis:int
    @property
    def lo(self):return min(self.a[self.axis],self.b[self.axis])
    @property
    def hi(self):return max(self.a[self.axis],self.b[self.axis])

def sweep_verify(pos,edges,routes):
    if len(set(pos))!=len(pos):return False
    if len(routes)!=len(edges):return False
    lines=defaultdict(list); planes=defaultdict(lambda:[[],[]]); links=[]
    vlines=defaultdict(list)
    for v,p in enumerate(pos):
        for i in range(3):vlines[i,tuple(p[k] for k in range(3) if k!=i)].append((p[i],v))
    for z in vlines.values():z.sort()
    def safe(u,v,p):
        if u.edge==v.edge:return True # checked self route already
        a,b=edges[u.edge],edges[v.edge]
        for w in (a.u,a.v):
            if w in (b.u,b.v) and p==pos[w]:return True
        return False
    for j,(e,R) in enumerate(zip(edges,routes)):
        if R is None or not 1<=len(R)<=3 or R[0][0]!=pos[e.u] or R[-1][1]!=pos[e.v]:return False
        axes=[]
        for k,(a,b) in enumerate(R):
            if k and a!=R[k-1][1]:return False
            I=[i for i in range(3) if a[i]!=b[i]]
            if len(I)!=1:return False
            i=I[0];axes.append(i)
            if k and i==axes[k-1]:return False
            link=Link(j,a,b,i);l=len(links);links.append(link)
            key=(i,tuple(a[k] for k in range(3) if k!=i))
            V=vlines.get(key,[])
            lo=bisect_left(V,(link.lo,-1));hi=bisect_right(V,(link.hi,len(pos)))
            if any(v not in (e.u,e.v) for _,v in V[lo:hi]):return False
            lines[key].append(l)
            for u in range(3):
                if u==i:continue
                x,y=sorted((i,u));z=3-x-y
                planes[x,y,a[z]][i!=x].append(l)
        if len(R)==3 and intersection(*R[0],*R[2]) is not None:return False
    # Parallel intervals. Positive overlap always invalid between distinct edges.
    for ids in lines.values():
        ids.sort(key=lambda j:(links[j].lo,links[j].hi))
        prv=None
        for j in ids:
            u=links[j]
            if prv is not None:
                v=links[prv]
                if v.hi>=u.lo:
                    p=list(u.a);p[u.axis]=u.lo
                    if v.hi>u.lo or not safe(u,v,tuple(p)):return False
            if prv is None or u.hi>links[prv].hi:prv=j
    # Each axis pair and fixed third coordinate gives a planar closed-segment sweep.
    for (x,y,zcoord),(hs,vs) in planes.items():
        if not hs or not vs:continue
        ys=sorted({links[j].a[y] for j in hs});idx={v:i for i,v in enumerate(ys)}
        events=[]
        for j in hs:
            l=links[j];events.extend([(l.lo,0,j),(l.hi,2,j)])
        for j in vs:events.append((links[j].a[x],1,j))
        events.sort()
        bit=BIT(len(ys));active=defaultdict(set);z=3-x-y
        for X,typ,j in events:
            u=links[j]
            if typ!=1:
                i=idx[u.a[y]]
                if typ==0:active[i].add(j);bit.add(i,1)
                else:active[i].remove(j);bit.add(i,-1)
            else:
                lo,hi=bisect_left(ys,u.lo),bisect_right(ys,u.hi)
                k=bit.sum(lo)+1;end=bit.sum(hi)
                while k<=end:
                    i=bit.kth(k);p=[0,0,0];p[x]=X;p[y]=ys[i];p[z]=zcoord
                    for other in active[i]:
                        if not safe(u,links[other],tuple(p)):return False
                    k+=len(active[i])
    return True

if __name__=="__main__":
    for n in [20,100,200]:
        p,e,R=cubic_diagonal(n)
        t=perf_counter();a=verify(p,e,R);aT=perf_counter()-t
        t=perf_counter();b=sweep_verify(p,e,R);bT=perf_counter()-t
        assert a and b
        print(f"valid n={n} m={len(e)} full geometry {aT:.6f}s -> sweep {bT:.6f}s = {aT/bT:.1f}x",flush=True)
    # Independently test arbitrary invalid geometries as well as valid.
    import random
    from free_bend_order import Edge,route
    rng=random.Random(623441);yes=no=0
    for i in range(1000):
        n=rng.randrange(2,9)
        p=rng.sample(list(__import__('itertools').product(range(4),repeat=3)),n)
        e=[];R=[]
        for u,v in combinations(range(n),2):
            if rng.random()>.4:continue
            axes=tuple(k for k in range(3) if p[u][k]!=p[v][k]);axes=list(axes);rng.shuffle(axes)
            if len(axes)==2 and rng.random()<.6:
                i,j=axes;axes=[i,j,i];d=rng.randrange(-2,6)
            else:d=None
            edge=Edge(u,v,tuple(axes));r=route(p,edge,d)
            if r is not None:e.append(edge);R.append(r)
        a=verify(p,e,R);b=sweep_verify(p,e,R)
        assert a==b,(p,e,R,a,b)
        yes+=a;no+=not a
    print(f"random exact comparison: {yes} valid {no} invalid; 0 mismatches")
