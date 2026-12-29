"""Exact shortcut for points in strictly convex cyclic order.
An edge is a complete chord, so its supporting line separates the convex hull cells.
A bounded face is uniquely its sign vector. Cells touching a missing hull edge
belong to the same outside face. No construction of edge-edge intersections.
"""
from fractions import Fraction as F
from itertools import combinations
from faces import sub,cross
def convex_sign_incidence(P,E,order=None):
    n=len(P)
    if order is None:order=list(range(n))
    assert len(order)==n and set(order)==set(range(n))
    E=sorted(set(tuple(sorted(x)) for x in E));S=set(E)
    # All side tests are input-coordinate arithmetic, no division needed.
    side=[]
    for a,b in E:
        x=sub(P[b],P[a]);side.append([cross(x,sub(p,P[a])) for p in P])
    outer=set()
    for u,v in zip(order,order[1:]+order[:1]):
        if tuple(sorted((u,v))) in S:continue
        sig=0
        for j,row in enumerate(side):
            # For a hull gap, both ends are on one side (or one lies on chord).
            assert row[u]*row[v]>=0 and row[u]+row[v]!=0
            if row[u]+row[v]>0:sig|=1<<j
        outer.add(sig)
    # Use the sign pattern itself as bounded cell ID, and -1 for outside.
    result={}
    for u,v in combinations(range(n),2):
        if (u,v) in S:continue
        sig=0;events={}
        for j,row in enumerate(side):
            a,b=row[u],row[v]
            assert a or b
            if (a or b)>0:sig|=1<<j
            if a*b<0:
                t=F(a,a-b)
                events[t]=events.get(t,0)^(1<<j)
        fs={-1 if sig in outer else sig}
        for t in sorted(events):
            sig^=events[t];fs.add(-1 if sig in outer else sig)
        result[u,v]=fs
    return result

def robust_trap_pack(P_order,E):
    """Order-only certificate: nonedges with no outside-compatible gap; pair separator edges."""
    n=len(P_order);pos={v:i for i,v in enumerate(P_order)}
    E=sorted(set(tuple(sorted(x)) for x in E));S=set(E)
    def side(a,b,v):
        if v==a or v==b:return 0
        x=(pos[b]-pos[a])%n;y=(pos[v]-pos[a])%n
        return 1 if y<x else -1
    rows=[[side(a,b,v) for v in range(n)] for a,b in E]
    gaps=[(u,v) for u,v in zip(P_order,P_order[1:]+P_order[:1]) if tuple(sorted((u,v))) not in S]
    gap_signs=[tuple(1 if r[u]+r[v]>0 else -1 for r in rows) for u,v in gaps]
    fixed={}
    for u,v in combinations(range(n),2):
        if (u,v) in S:continue
        s=tuple(0 if r[u]*r[v]<0 else 1 if (r[u] or r[v])>0 else -1 for r in rows)
        if not any(all(not x or x==y for x,y in zip(s,g)) for g in gap_signs):fixed[u,v]=s
    # Every trapped chord is in a bounded face. Opposite signs on a common noncrossed edge separate.
    adj={u:set() for u in fixed}
    for u,v in combinations(fixed,2):
        if any(x*y==-1 for x,y in zip(fixed[u],fixed[v])):adj[u].add(v);adj[v].add(u)
    best=[]
    def dfs(chosen,C):
        nonlocal best
        if len(chosen)>len(best):best=chosen[:]
        while C:
            if len(chosen)+len(C)<=len(best):return
            u=max(C,key=lambda v:len(C&adj[v]));C.remove(u);dfs(chosen+[u],C&adj[u])
    dfs([],set(fixed))
    return best,{'trapped':len(fixed)}
