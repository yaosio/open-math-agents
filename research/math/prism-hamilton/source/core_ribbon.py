"""Ribbon surgery intersection matrix for a selected abstract connector matching.
Constructs it directly from a red spanning-tree Hamilton trace. Validates final witnesses.
"""
from ribbon_twins import rank,solve
from itertools import product
import random

def traced_core(C,phase,opt,mask,with_dirs=False,twisted=()):
    # Return the cycle components and labelled edge order of red trace.
    S={v for c in C for v in c}; n=max(S)+1
    V=S|{v+n for v in S};edges=[];R=set();m=len(opt)
    for i,(u,v,_) in enumerate(opt):
        if mask>>i&1:
            if i in twisted:edges.extend(((u,v+n,('C',i,0)),(u+n,v,('C',i,1))))
            else:edges.extend(((u,v,('C',i,0)),(u+n,v+n,('C',i,1))))
            R.update((u,v))
    for j,(c,p) in enumerate(zip(C,phase)):
        for i,u in enumerate(c):v=c[(i+1)%len(c)];z=(i+p)%2;edges.append((u+n*z,v+n*z,('M',j,i)))
    edges.extend((u,u+n,('R',u)) for u in S-R)
    A={u:[] for u in V}
    for i,(u,v,lab) in enumerate(edges):A[u].append((v,i));A[v].append((u,i))
    assert all(len(a)==2 for a in A.values())
    cycles=[];seen=set();dirs={}
    for x in sorted(V):
        if x in seen:continue
        u=x;prev=-1;order=[]
        while u not in seen:
            seen.add(u);v,e=next((v,e) for v,e in A[u] if e!=prev);order.append(edges[e][2]);dirs[edges[e][2]]=(u,v);u=v;prev=e
        assert u==x;cycles.append(order)
    return (cycles,dirs) if with_dirs else cycles

def intersection(C,phase,opt):
    k=len(C);M=len(opt);P=list(range(k));cy={v:i for i,c in enumerate(C) for v in c};T=0
    def root(i):
        while i!=P[i]:i=P[i]
        return i
    for i,(u,v,_) in enumerate(opt):
        a,b=root(cy[u]),root(cy[v])
        if a!=b:T|=1<<i;P[a]=b
    if T.bit_count()!=k-1:return None
    C0,dirs=traced_core(C,phase,opt,T,with_dirs=True);assert len(C0)==1;pos={lab:i for i,lab in enumerate(C0[0])};ends=[];rows=[0]*M
    for i,(u,v,_) in enumerate(opt):
        if T>>i&1:a,b=pos['C',i,0],pos['C',i,1]
        else:a,b=pos['R',u],pos['R',v]
        ends.append(tuple(sorted((a,b))))
        # Tree connector deletion disconnects. For other connectors, the two
        # removed rungs point the same direction iff surgery keeps one circuit.
        if not T>>i&1:
            if (dirs['R',u][0]==u)==(dirs['R',v][0]==v):rows[i]|=1<<i
    for i,(a,b) in enumerate(ends):
        for j,(c,d) in enumerate(ends[:i]):
            if (a<c<b)!=(a<d<b):rows[i]|=1<<j;rows[j]|=1<<i
    return rows,T

def find(C,phase,opt,stats=None):
    Q=intersection(C,phase,opt)
    if Q is None:return None
    R,T=Q;x,reason,tests,steps=solve(R)
    if stats is not None:stats['matrix_'+reason]+=1;stats['matrix_tests']+=tests;stats['matrix_compressions']+=steps
    if x is None:return None
    mask=x^T;allmask=(1<<len(opt))-1
    assert len(traced_core(C,phase,opt,mask))==len(traced_core(C,phase,opt,allmask^mask))==1
    return tuple((mask>>i)&1 for i in range(len(opt)))

if __name__=='__main__':
    from mixed_core import planar,families,core
    from collections import Counter
    stats=Counter();rng=random.Random(2507)
    for n in (4,6,8,10,12):
        for G in planar(n):
            for C in families(G):
                D=core(G,C)
                if D is None:continue
                # Exact all choices for n<=8, sampled connector selections/phase for later sizes.
                opts=product(*D[3]) if n<=8 else [tuple(rng.choice(o) for o in D[3]) for _ in range(2)]
                for opt in opts:
                    phase=(0,)+tuple(rng.randrange(2) for _ in C[1:]);Q=intersection(C,phase,opt)
                    if Q is None:continue
                    R,T=Q
                    for s in range(1<<len(R)):
                        assert len(traced_core(C,phase,opt,T^s))==1+s.bit_count()-rank(R,s),(G,C,opt,phase,s,R,T)
                        stats['nullity_checks']+=1
                    find(C,phase,opt,stats);stats['matrices']+=1
        print(n,stats,flush=True)
