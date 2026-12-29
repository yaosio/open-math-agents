"""Construct a nondefault majority pairing at a specified cap using one designated twisted connector.
For D=1 this restricted-family test is exact; D=2 tries one unbalanced cycle per color.
"""
from mixed_core import graph,core,reconstruct,even_cycles,planar
from signed_connector_packing import pack
from itertools import product,combinations
from collections import Counter
import time

def is_nondefault(G,C,w,cap):
    n,A=graph(G);D=reconstruct(G,C,w);degree=[[0]*(2*n) for _ in range(2)];adj=[{} for _ in range(2)];adj=[{v:[] for v in range(2*n+6)} for _ in (0,1)]
    def add(col,u,v):adj[col][u].append(v);adj[col][v].append(u)
    ports={e:j for j,(v,e) in enumerate(A[cap])};counts=[0,0];common=None
    for e,(u,v) in enumerate(G):
        for z in (0,1):
            col=D[e]>>z&1;degree[col][u+n*z]+=1;degree[col][v+n*z]+=1
            if cap in (u,v):
                out=v if u==cap else u;add(col,out+n*z,2*n+ports[e]+3*z);counts[col]+=1
                if D[e] in (0,3):common=ports[e]
            else:add(col,u+n*z,v+n*z)
    for v in range(n):
        if v==cap:continue
        c=int(degree[1][v]==1);add(c,v,v+n)
    maj=counts.index(4);assert common is not None and counts[1-maj]==2
    a=2*n+common;b=2*n+common+3;seen={a};q=[a]
    for u in q:
        for v in adj[maj][u]:
            if v not in seen:seen.add(v);q.append(v)
    return b not in seen

def nondefault(G,C,cap):
    D=core(G,C)
    if D is None:return None
    S,mixed,comps,groups=D;k=len(C);d=len(groups)-2*(k-1)
    if d not in (1,2) or cap not in S:return None
    cy={v:i for i,c in enumerate(C) for v in c};par={v:i&1 for c in C for i,v in enumerate(c)}
    def sign(u,v,p):return int(par[u]==par[v])^p[cy[u]]^p[cy[v]]
    for g,Gp in enumerate(groups):
        for j,(u,v,path) in enumerate(Gp):
            if cap not in (u,v):continue
            for p0 in product((0,1),repeat=k-1):
                p=(0,)+p0
                if sign(u,v,p)!=1:continue
                rest=groups[:g]+groups[g+1:]
                def allowed(i,j,c):
                    x,y,_=rest[i][j];return c==0 or sign(x,y,p)==0
                W=pack(C,rest,lift_blue=(d==2),allowed=allowed)
                if W is None:continue
                opts=[None]*len(groups);colors=[None]*len(groups);opts[g]=Gp[j];colors[g]=1
                for a,c,b in W:
                    a+=a>=g;opts[a]=groups[a][b];colors[a]=c
                w=tuple(opts),tuple(colors),(0,)*k
                assert is_nondefault(G,C,w,cap),(G,C,cap,w)
                return w
    return None

def weighted_families(G,target):
    C=[(bits,c) for bits,c in even_cycles(G,target+2) if len(c)-2<=target];C.sort(key=lambda x:-len(x[1]))
    def rec(at,used,left,chosen):
        if left==0:yield tuple(chosen);return
        for i in range(at,len(C)):
            bits,c=C[i];w=len(c)-2
            if w<=left and not bits&used:yield from rec(i+1,used|bits,left-w,chosen+[c])
    yield from rec(0,0,target,[])

def test(n):
    S=Counter();d=1 if n%4==2 else 2;target=n//2-2+d
    for G in planar(n):
        _,A=graph(G);queries={(v,tuple(sorted((a,b)))) for v in range(n) for (a,_),(b,_) in combinations(A[v],2)};active=set(queries);S['queries']+=len(queries)
        for C in weighted_families(G,target):
            if not active:break
            for c in C:
                for i,v in enumerate(c):
                    q=(v,tuple(sorted((c[i-1],c[(i+1)%len(c)]))))
                    if q in active:
                        W=nondefault(G,C,v)
                        if W:active.remove(q)
        S['unresolved']+=len(active);S['graphs']+=1
        if not active:S['all_caps']+=1
    return S
if __name__=='__main__':
    t=time.monotonic()
    for n in (6,8,10,12,14,16):
        print(n,test(n),'sec',time.monotonic()-t,flush=True)
