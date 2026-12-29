"""Exact free-gap solver for U-only schema, no reciprocal middle types in same plane."""
from free_bend_order import Edge, route, self_ok, pair_ok, intersection,verify
from itertools import combinations,product
from time import perf_counter
import random,bisect

def setup(pos,edges,signs):
    if len(set(pos))!=len(pos):return None
    levels=[sorted({p[i] for p in pos}) for i in range(3)]
    B=len(edges)+2
    pos=[tuple(B*(1+levels[i].index(p[i])) for i in range(3)) for p in pos]
    fixed={};free={}
    for j,e in enumerate(edges):
        if len(e.axes)==3 and e.axes[0]==e.axes[2]:
            if signs.get(j) not in (-1,1):raise ValueError("missing U sign")
            free[j]=(e.axes[0],e.axes[1],signs[j])
        else:
            R=route(pos,e)
            if not self_ok(pos,e,R):return None
            fixed[j]=R
    for j,k in combinations(fixed,2):
        if not pair_ok(pos,edges[j],edges[k],fixed[j],fixed[k]):return None
    for j,k in combinations(free,2):
        i,u,_=free[j];a,v,_=free[k]
        if i!=a and i==v and a==u:
            z=3-i-a
            if pos[edges[j].u][z]==pos[edges[k].u][z]:raise ValueError("reciprocal middle links in same plane")
    domain={}
    for j,(i,u,s) in free.items():
        e=edges[j];c,d=pos[e.u][i],pos[e.v][i]
        slots=[t for t in range(1,B*(len(levels[i])+1)) if t%B!=0 and ((t>max(c,d)) if s==1 else (t<min(c,d)))]
        slots.sort(reverse=s==-1)
        domain[j]=[]
        for t in slots:
            R=route(pos,e,t)
            if self_ok(pos,e,R) and all(pair_ok(pos,e,edges[k],R,S) for k,S in fixed.items()):domain[j].append(t)
        if not domain[j]:return None
    return pos,free,fixed,domain

def solve_u(pos,edges,signs):
    C=setup(pos,edges,signs)
    if C is None:return None
    pos,free,fixed,D=C
    depth={j:v[0] for j,v in D.items()};updates=0
    while True:
        R={j:route(pos,edges[j],depth[j]) for j in free};changed=False
        for j,k in combinations(free,2):
            shared=set((edges[j].u,edges[j].v))&set((edges[k].u,edges[k].v))
            allowed=pos[next(iter(shared))] if len(shared)==1 else None
            for a,L in enumerate(R[j]):
                for b,M in enumerate(R[k]):
                    ans=intersection(*L,*M)
                    if ans is None or (allowed is not None and ans==(allowed,allowed)):continue
                    if a==1 and b==1:continue # only same-axis free-depth tie, perturb after convergence
                    if a!=1 and b!=1:return None # outward inclusion
                    e,f,outer=(j,k,a) if b==1 else (k,j,b)
                    i,_,s=free[e];fi,_,fs=free[f]
                    assert i==fi
                    start=pos[edges[e].u if outer==0 else edges[e].v][i]
                    limit=depth[e] if s==fs else start
                    opts=[v for v in D[f] if fs*v>fs*limit]
                    if not opts:return None
                    new=opts[0];assert fs*new>fs*depth[f]
                    depth[f]=new;updates+=1;changed=True;break
                if changed:break
            if changed:break
        if not changed:break
    # Distinct rational depths inside tiny perturbations, with exact integer scaling.
    L=len(edges)+2
    newpos=[tuple(x*L for x in p) for p in pos]
    newR=[]
    for j,e in enumerate(edges):
        if j in free:newR.append(route(newpos,e,depth[j]*L+j+1))
        else:newR.append(route(newpos,e))
    assert verify(newpos,edges,newR)
    return newpos,newR,updates

def brute_u(pos,edges,signs):
    C=setup(pos,edges,signs)
    if C is None:return False
    pos,free,fixed,D=C
    js=list(free)
    for vals in product(*(D[j] for j in js)):
        ds=dict(zip(js,vals))
        if len(set((free[j][0],ds[j]) for j in js))!=len(js):continue
        R=[route(pos,e,ds[j]) if j in free else fixed[j] for j,e in enumerate(edges)]
        if verify(pos,edges,R):return True
    return False

if __name__=="__main__":
    rng=random.Random(6723);tests=0;yes=0;forced=0;maxupdates=0
    for trial in range(450):
        n=rng.randrange(2,5);pos=[];edges=[];signs={}
        for j in range(n):
            axis=rng.randrange(3);middle=(axis+1)%3
            a=[rng.randrange(3) for _ in range(3)];b=a[:]
            b[axis]=rng.randrange(3);b[middle]=(b[middle]+rng.randrange(1,3))%3
            u=len(pos);pos += [tuple(a),tuple(b)];edges.append(Edge(u,u+1,(axis,middle,axis)));signs[j]=rng.choice((-1,1))
        if len(set(pos))<len(pos):continue
        a=solve_u(pos,edges,signs);b=brute_u(pos,edges,signs)
        assert (a is not None)==b,(pos,edges,signs,a,b)
        tests+=1;yes+=b
        if a and a[-1]:forced+=1;maxupdates=max(maxupdates,a[-1])
    print(f"U-only cyclic free-gap solver: {tests} independent exhaustive geometry comparisons, {yes} yes, {tests-yes} no, {forced} feasible cases needed propagation (max {maxupdates}), 0 mismatches")
