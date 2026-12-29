"""Partition x binary linear matroid intersection for tight or one-surplus mixed cores.
A lift column is incidence plus a sign row. A basis of size k is a connected
unicyclic signed graph with an odd-sign cycle, exactly one twisted residual band.
"""
from collections import deque,Counter

def pack(C,groups,lift_red=False,lift_blue=False,allowed=None):
    k=len(C);cy={v:i for i,c in enumerate(C) for v in c};par={v:i&1 for c in C for i,v in enumerate(c)}
    target=2*(k-1)+lift_red+lift_blue;E=[];bygroup=[[] for _ in groups]
    for i,G in enumerate(groups):
        for j,(u,v,path) in enumerate(G):
            a,b=cy[u],cy[v];sgn=int(par[u]==par[v]);base=(1<<a)^(1<<b)
            for c,lift in ((0,lift_blue),(1,lift_red)):
                if allowed is not None and not allowed(i,j,c):continue
                vec=(base|((sgn<<k) if lift else 0))<<(c*(k+1))
                if not vec:continue
                bygroup[i].append(len(E));E.append((i,c,j,vec))
    I=set()
    while len(I)<target:
        current=sorted(I);basis={}
        for p,e in enumerate(current):
            x=E[e][3];mask=1<<p
            while x:
                j=x.bit_length()-1
                if j not in basis:basis[j]=(x,mask);break
                a,b=basis[j];x^=a;mask^=b
            assert x
        used={E[e][0] for e in I};src=[e for e,(i,*_) in enumerate(E) if i not in used];q=deque(src);prev={e:None for e in src};sink=None
        while q:
            e=q.popleft();g,c,j,vec=E[e]
            if e in I:ns=(f for f in bygroup[g] if f not in I)
            else:
                x=vec;mask=0
                while x:
                    a=x.bit_length()-1
                    if a not in basis:break
                    u,v=basis[a];x^=u;mask^=v
                if x:sink=e;break
                ns=(current[p] for p in range(len(current)) if mask>>p&1)
            for f in ns:
                if f not in prev:prev[f]=e;q.append(f)
        if sink is None:return None
        p=[];e=sink
        while e is not None:p.append(e);e=prev[e]
        I.symmetric_difference_update(p);assert len({E[e][0] for e in I})==len(I)
    return [(E[e][0],E[e][1],E[e][2]) for e in I]

def exact(C,groups):
    k=len(C);D=len(groups)-2*(k-1)
    if D not in (0,1):raise ValueError('only exact for deficit 0 or 1')
    w=pack(C,groups,lift_red=(D==1));
    if w is None:return None
    opt=[None]*len(groups);cols=[None]*len(groups)
    for g,c,j in w:opt[g]=groups[g][j];cols[g]=c
    assert None not in opt
    return tuple(opt),tuple(cols),(0,)*k

if __name__=='__main__':
    from mixed_core import planar,families,core,solve_core,reconstruct
    import time
    st=time.monotonic();S=Counter()
    for n in (4,6,8,10,12,14,16):
        for G in planar(n):
            for C in families(G):
                D=core(G,C)
                if D is None:continue
                d=len(D[3])-2*(len(C)-1)
                if d not in (0,1):continue
                a=solve_core(G,C);b=exact(C,D[3]);assert (a is None)==(b is None),(G,C,d,a,b)
                if b:reconstruct(G,C,b);S['solved_'+str(d)]+=1
                S['tested_'+str(d)]+=1
        print(n,S,'sec',time.monotonic()-st,flush=True)
