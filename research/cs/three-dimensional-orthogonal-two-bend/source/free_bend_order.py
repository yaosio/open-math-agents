"""Exact inner solver: fixed vertex weak orders, route axes, free bend gaps.
No unbounded-coordinate brute force. Only checks one 2D-order relation per route pair.
"""
from itertools import combinations, permutations
from collections import defaultdict, deque
from time import perf_counter
from dataclasses import dataclass
import random

@dataclass(frozen=True)
class Edge:
    u:int; v:int; axes:tuple; gap:int|None=None

def compress(pos,edges):
    levels=[sorted({p[i] for p in pos}) for i in range(3)]
    B=len(edges)+2
    v=[tuple(B*(1+levels[i].index(p[i])) for i in range(3)) for p in pos]
    groups=defaultdict(list)
    for j,e in enumerate(edges):
        if len(e.axes)==3 and e.axes[0]==e.axes[2]:
            i=e.axes[0]
            if not isinstance(e.gap,int) or not 0<=e.gap<=len(levels[i]):raise ValueError("invalid free gap")
            groups[i,e.gap].append(j)
    depths={}
    for (i,g),js in groups.items():
        for k,j in enumerate(js,1):depths[j]=B*g+k
    return v,groups,depths

def route(pos,e,d=None):
    a,b=pos[e.u],pos[e.v];axes=e.axes
    if not 1<=len(axes)<=3 or any(i not in (0,1,2) for i in axes) or any(i==j for i,j in zip(axes,axes[1:])):return None
    cur=list(a);links=[]
    for k,i in enumerate(axes):
        before=tuple(cur)
        cur[i]=d if len(axes)==3 and k==0 and axes[0]==axes[2] else b[i]
        if cur[i]==before[i]:return None
        links.append((before,tuple(cur)))
    return links if tuple(cur)==b else None

def intersection(a,b,c,d):
    lo=tuple(max(min(x,y),min(z,w)) for x,y,z,w in zip(a,b,c,d))
    hi=tuple(min(max(x,y),max(z,w)) for x,y,z,w in zip(a,b,c,d))
    return None if any(x>y for x,y in zip(lo,hi)) else (lo,hi)

def self_ok(pos,e,R):
    if R is None:return False
    if len(R)==3 and intersection(*R[0],*R[2]) is not None:return False
    for i,p in enumerate(pos):
        if i in (e.u,e.v):continue
        if any(intersection(a,b,p,p) is not None for a,b in R):return False
    return True

def pair_ok(pos,e,f,R,S):
    shared=set((e.u,e.v))&set((f.u,f.v))
    allowed=pos[next(iter(shared))] if len(shared)==1 else None
    for a,b in R:
        for c,d in S:
            ans=intersection(a,b,c,d)
            if ans is not None and (allowed is None or ans!=(allowed,allowed)):return False
    return True

def constraints(pos,edges):
    if len(set(pos))!=len(pos):return None
    pos,groups,depths=compress(pos,edges)
    R=[route(pos,e,depths.get(j)) for j,e in enumerate(edges)]
    if not all(self_ok(pos,e,P) for e,P in zip(edges,R)):return None
    group_of={j:k for k,js in groups.items() for j in js}
    arcs=defaultdict(list)
    for j,k in combinations(range(len(edges)),2):
        e,f=edges[j],edges[k]
        a=pair_ok(pos,e,f,R[j],R[k])
        if j in group_of and group_of[j]==group_of.get(k):
            # Representative depths are initially increasing in edge index order.
            b=pair_ok(pos,e,f,route(pos,e,depths[k]),route(pos,f,depths[j]))
            if not a and not b:return None
            if a!=b:
                arcs[group_of[j]].append((j,k) if a else (k,j))
        elif not a:return None
    return pos,groups,depths,arcs

def topo(js,arcs):
    deg=dict.fromkeys(js,0);adj=defaultdict(list)
    for a,b in arcs:adj[a].append(b);deg[b]+=1
    queue=deque(x for x in js if deg[x]==0);seq=[]
    while queue:
        x=queue.popleft();seq.append(x)
        for y in adj[x]:
            deg[y]-=1
            if deg[y]==0:queue.append(y)
    return seq if len(seq)==len(js) else None

def solve(pos,edges):
    C=constraints(pos,edges)
    if C is None:return None
    pos,groups,depths,arcs=C
    for k,js in groups.items():
        order=topo(js,arcs[k])
        if order is None:return None
        for a,d in zip(order,sorted(depths[j] for j in js)):depths[a]=d
    routes=[route(pos,e,depths.get(j)) for j,e in enumerate(edges)]
    assert verify(pos,edges,routes)
    return pos,routes

def verify(pos,edges,routes):
    return all(self_ok(pos,e,R) for e,R in zip(edges,routes)) and all(pair_ok(pos,edges[j],edges[k],routes[j],routes[k]) for j,k in combinations(range(len(edges)),2))

def brute(pos,edges):
    """Independent comparison: enumerate actual free-depth assignments then test geometry."""
    if len(set(pos))!=len(pos):return False
    pos,groups,depths=compress(pos,edges)
    g=list(groups.values())
    def visit(i):
        if i==len(g):return verify(pos,edges,[route(pos,e,depths.get(j)) for j,e in enumerate(edges)])
        js=g[i];ds=sorted(depths[j] for j in js)
        for perm in permutations(ds):
            depths.update(zip(js,perm))
            if visit(i+1):return True
        return False
    return visit(0)

def cycle_instance(extra=0):
    # Four same-gap free bends: middle intervals form a rectangle in yz.
    # At each corner, an arm approaching from the left must end before one from the right.
    # Orient each projected interval with its right-side arm at the first corner,
    # left-side arm at the next corner. This gives a strict directed 4-cycle.
    pos=[];edges=[]
    corners=[(0,0),(1,0),(1,1),(0,1)]
    for i in range(4):
        a,b=corners[i],corners[(i+1)%4]
        u=len(pos);pos += [(1,*a),(0,*b)]
        j=1 if a[0]!=b[0] else 2
        edges.append(Edge(u,u+1,(0,j,0),1))
    for i in range(extra):
        u=len(pos);pos += [(0,3+i,4),(1,3+i,5)]
        edges.append(Edge(u,u+1,(0,2,0),1))
    return pos,edges

if __name__=='__main__':
    p,e=cycle_instance()
    C=constraints(p,e);assert C is not None
    print("4-cycle precedence:",dict(C[3]))
    assert solve(p,e) is None and not brute(p,e)
    rng=random.Random(4176);tests=0;ok=0
    # Random collections of only same-axis U routes, deliberately generating many
    # feasible and infeasible inner instances with same-gap order conflicts.
    for it in range(500):
        n=rng.randrange(1,7);p=[];e=[]
        for j in range(n):
            a=(rng.randrange(4),rng.randrange(4));k=rng.choice((1,2))
            b=list(a);b[k-1]=(b[k-1]+rng.randrange(1,4))%4
            x,y=rng.choice((0,1)),rng.choice((0,1));u=len(p)
            p += [(x,*a),(y,*b)];e.append(Edge(u,u+1,(0,k,0),1))
        if len(set(p))<len(p) or len({a[0] for a in p})<2:continue
        a=solve(p,e) is not None;b=brute(p,e)
        assert a==b,(p,e,a,b)
        tests+=1;ok+=a
    print(f"Exact full geometric enumeration vs DAG: {tests} controls, {ok} feasible, {tests-ok} infeasible, 0 disagreements")
    # Same input, same exact decision. Brute all actual ranks on an unsat cycle.
    p,e=cycle_instance(extra=3);s=perf_counter();a=solve(p,e);t1=perf_counter()-s
    s=perf_counter();b=brute(p,e);t2=perf_counter()-s
    assert a is None and not b
    print(f"7 free bends, all 7! actual depth orders fail: exact brute {t2:.6f}s, DAG {t1:.6f}s, ratio {t2/t1:.1f}x")
