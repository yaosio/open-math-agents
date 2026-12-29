"""Conditional inverse 3-pair smoothing via three distinct middle-axis detours."""
from free_bend_order import Edge, verify
from sweep_verify import sweep_verify
from itertools import combinations

def axis(a,b):
    q=[i for i in range(3) if a[i]!=b[i]]
    return q[0] if len(q)==1 else None

def signport(a,b):
    i=axis(a,b)
    return None if i is None else (i,1 if b[i]>a[i] else -1)

def simplify(points,oldport):
    out=[]
    for p in points:
        if out and p==out[-1]:continue
        if len(out)>=2 and axis(out[-2],out[-1])==axis(out[-1],p):
            out.pop()
            if out[-1]==p:continue
        out.append(p)
    R=list(zip(out,out[1:]))
    if not R or len(R)>3 or signport(*R[0])!=oldport:return None
    return R

def lift(pos,edges,routes,selected):
    """Find either of two cyclic center configurations; fixed unaffected routes."""
    selected=tuple(selected)
    if len(selected)!=3 or len(set(selected))!=3:return None
    E=[edges[j] for j in selected]
    if len({u for e in E for u in (e.u,e.v)})!=6:return None
    byaxis={}
    for j in selected:
        R=routes[j]
        if len(R)!=3:return None
        axes=[axis(a,b) for a,b in R]
        if len(set(axes))!=3 or None in axes:return None
        byaxis[axes[1]]=j
    if len(byaxis)!=3:return None
    for k in (1,2):
        v=[None]*3
        for i,j in byaxis.items():
            keep=(i+k)%3;v[keep]=routes[j][1][0][keep]
        v=tuple(v)
        if v in pos:continue
        newpos=pos+[v];newedges=[];newroutes=[];ok=True
        for i,j in byaxis.items():
            e=edges[j];a,b=pos[e.u],pos[e.v];B,C=routes[j][1]
            keep=(i+k)%3;detour=3-i-keep
            if not min(B[i],C[i])<v[i]<max(B[i],C[i]) or B[detour]==v[detour]:
                ok=False;break
            for u,P,Q in [(e.u,a,B),(e.v,b,C)]:
                D=list(Q);D[detour]=v[detour]
                r=simplify([P,Q,tuple(D),v],signport(P,Q))
                if r is None:ok=False;break
                newedges.append(Edge(u,len(pos),tuple(axis(*L) for L in r)));newroutes.append(r)
            if not ok:break
        if not ok:continue
        newedges += [e for j,e in enumerate(edges) if j not in selected]
        newroutes += [R for j,R in enumerate(routes) if j not in selected]
        if sweep_verify(newpos,newedges,newroutes):return newpos,newedges,newroutes
    return None

if __name__=="__main__":
    p=[(-2,-3,0),(2,-1,2),(0,-2,-3),(2,2,-1),(-3,0,-2),(-1,2,2)]
    E=[Edge(0,1,(1,0,2)),Edge(2,3,(2,1,0)),Edge(4,5,(0,2,1))]
    from free_bend_order import route
    R=[route(p,e) for e in E]
    assert verify(p,E,R) and sweep_verify(p,E,R)
    A=lift(p,E,R,[0,1,2]);assert A is not None
    assert verify(*A)
    print("PASS smoothing example: 3 disjoint two-bend edges -> all six distinct ports at degree-six center",A[0][-1],"route link counts",[len(x) for x in A[2]])
