"""Union-find equality classes and exact possible-conflict edge pruning."""
from collections import defaultdict,deque
from itertools import combinations
from time import perf_counter
from free_bend_order import Edge,route,pair_ok,self_ok

class DSU:
    def __init__(self,n):self.p=list(range(n));self.sz=[1]*n
    def find(self,x):
        while self.p[x]!=x:self.p[x]=self.p[self.p[x]];x=self.p[x]
        return x
    def union(self,a,b):
        a,b=self.find(a),self.find(b)
        if a==b:return
        if self.sz[a]<self.sz[b]:a,b=b,a
        self.p[b]=a;self.sz[a]+=self.sz[b]

def tie_classes(n,es):
    ds=[DSU(n) for _ in range(3)]
    for e in es:
        for i in range(3):
            if i not in e.axes:ds[i].union(e.u,e.v)
    cls=[tuple(d.find(v) for d in ds) for v in range(n)]
    # Point injectivity.
    if len(set(cls))<n:return None
    # A non-repeated axis occurs in exactly one link and must change.
    for e in es:
        if any(e.axes.count(i)==1 and cls[e.u][i]==cls[e.v][i] for i in set(e.axes)):return None
    return cls

def possible_pairs(cls,es):
    buckets=defaultdict(set)
    for j,e in enumerate(es):
        for i in range(3):
            buckets[i,cls[e.u][i]].add(j);buckets[i,cls[e.v][i]].add(j)
    return set(p for b in buckets.values() for p in combinations(sorted(b),2))

def verify_filtered(pos,es,R):
    cls=tie_classes(len(pos),es)
    if cls is None:return False
    # Verify that candidate drawing uses no gratuitous vertex ties, and free
    # coordinates are distinct from every vertex level and each other.
    for i in range(3):
        if len({p[i] for p in pos})!=len({v[i] for v in cls}):
            raise ValueError("gratuitous coordinate ties")
    for e,P in zip(es,R):
        if P is None or not self_ok(pos,e,P):return False
    free=[set() for _ in range(3)]
    vertexlevels=[{p[i] for p in pos} for i in range(3)]
    for e,P in zip(es,R):
        if len(e.axes)==3 and e.axes[0]==e.axes[2]:
            i=e.axes[0];d=P[0][1][i]
            if d in free[i] or d in vertexlevels[i]:raise ValueError("nongeneric free depths")
            free[i].add(d)
    pp=possible_pairs(cls,es)
    return all(pair_ok(pos,es[j],es[k],R[j],R[k]) for j,k in pp)

def cubic_diagonal(n):
    # Cycle and diametric matching; <=3 incoming/outgoing by natural vertex order.
    base=set(tuple(sorted((i,(i+1)%n))) for i in range(n))
    base.update((i,i+n//2) for i in range(n//2))
    edges=sorted(base);L=[0]*n;R=[0]*n
    for u,v in edges:L[u]+=1;R[v]+=1
    padded=edges[:]
    dl=[i for i in range(n) for _ in range(3-L[i])]
    dr=[i for i in range(n) for _ in range(3-R[i])]
    padded+=list(zip(dl,dr))
    E=set(range(len(padded)));colors={}
    # Decompose 3-regular bipartite multigraph into 3 perfect matchings.
    for c in range(3):
        adj=[[] for _ in range(n)]
        for j in E:adj[padded[j][0]].append(j)
        mate=[None]*n
        def augment(u,seen):
            for j in adj[u]:
                v=padded[j][1]
                if v in seen:continue
                seen.add(v)
                if mate[v] is None or augment(padded[mate[v]][0],seen):
                    mate[v]=j;return True
            return False
        for u in range(n):assert augment(u,set())
        for j in mate:colors[j]=c;E.remove(j)
    es=[Edge(u,v,(colors[j],(colors[j]+2)%3,(colors[j]+1)%3)) for j,(u,v) in enumerate(edges)]
    pos=[(i,i,i) for i in range(n)]
    routes=[route(pos,e) for e in es]
    return pos,es,routes

if __name__=="__main__":
    # A real valid degree-three drawing from the prior diagonal scheme.
    p,e,R=cubic_diagonal(200)
    t=perf_counter();a=all(pair_ok(p,e[j],e[k],R[j],R[k]) for j,k in combinations(range(len(e)),2));t1=perf_counter()-t
    t=perf_counter();b=verify_filtered(p,e,R);t2=perf_counter()-t
    assert a and b
    C=possible_pairs(tie_classes(len(p),e),e)
    print(f"vertices={len(p)}, edges={len(e)}, full geometric pairs={len(e)*(len(e)-1)//2}, possible pairs={len(C)}, {t1:.5f}s -> {t2:.5f}s, {t1/t2:.2f}x (filtered includes vertex-route checks)")
