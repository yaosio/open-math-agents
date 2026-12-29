"""All connector options at fixed mixed family/phase: polynomial reduction to
binary delta-matroid intersection, with practical GF(256) positive witnesses.

Each original connector group contributes many selectable band/color copies,
exactly one must be selected. Duplicated virtual endpoints separate potential
bands, preserving parity/order for any chosen distinct actual endpoints.
Two dummy tree references and a partition-complement matrix encode the exact
problem as complementary principal minors. Randomized misses inconclusive.
"""
from mixed_core import core,reconstruct
from flexible_ribbon import expanded
from symmetric_partition import witness
from core_ribbon import traced_core
from collections import defaultdict,Counter
import numpy as np

def prepare(C,choices,phase):
    vs=defaultdict(list);opts=[]
    for i,L in enumerate(choices):
        for j,(u,v,path) in enumerate(L):
            k=len(opts);opts.append((i,j,u,v,path));vs[u].append((k,0));vs[v].append((k,1))
    n0=max(max(c) for c in C)+1;new=[];end={}
    for c in C:
        z=[]
        for v in c:
            z.append(v)
            for item in vs[v]:
                z.extend((n0,n0+1));end[item]=n0+1;n0+=2
        new.append(tuple(z))
    vopts=[(end[k,0],end[k,1],()) for k in range(len(opts))]
    R,CC,dummy=expanded(tuple(new),tuple(vopts),phase)
    h=len(C)-1;m=len(opts);loc=list(range(h,h+m))+list(range(h));R=[sum(1<<j for j,b in enumerate(loc) if R[a]>>b&1) for a in loc]
    return opts,R,h

def instance(C,choices,phase):
    opts,R,h=prepare(C,choices,phase);m=len(opts);n0=2*(m+h);A=[0]*n0;B=[0]*n0
    slots=[list(range(m))+list(range(2*m,2*m+h)),list(range(m,2*m))+list(range(2*m+h,2*m+2*h))]
    forcedA=sum(1<<i for i in range(2*m,n0))
    for ids in slots:
        for i,j in enumerate(ids):A[j]=sum(1<<ids[k] for k in range(m+h) if R[i]>>k&1)
    groups=[[] for _ in choices]
    for k,(g,j,*_) in enumerate(opts):groups[g]+=[k,k+m]
    n=n0
    # Complement has exactly all but one option of each group:
    # k-1 mandatory rows with [I|1] on k leaves. Alternating block has
    # full rank iff exactly k-1 of the leaves are present.
    for ids in groups:
        for i,v in enumerate(ids[:-1]):
            A.append(0);B.append((1<<v)|(1<<ids[-1]));B[v]|=1<<n;B[ids[-1]]|=1<<n;n+=1
    forcedB=sum(1<<i for i in range(n0,n))
    return opts,A,B,forcedA,forcedB

def solve(G,C,phase=None,rng=None,attempts=4,stats=None):
    D=core(G,C)
    if D is None:return None
    if phase is None:phase=(0,)*len(C)
    opts,A,B,fa,fb=instance(C,D[3],phase);m=len(opts)
    if stats is not None:stats['calls']+=1;stats['max_augmented']=max(stats['max_augmented'],len(A))
    if len(A)>=256:
        if stats is not None:stats['field_limit']+=1
        return None
    S=witness(A,B,forcedA=fa,forcedB=fb,attempts=attempts,rng=rng)
    if S is None:return None
    redblue=(1<<len(A))-1^S
    opt=[None]*len(D[3]);cols=[None]*len(D[3])
    for i,(g,j,*_) in enumerate(opts):
        for c,k in ((0,i),(1,m+i)):
            if redblue>>k&1:
                assert opt[g] is None;opt[g]=D[3][g][j];cols[g]=c
    assert None not in opt
    W=tuple(opt),tuple(cols),phase
    reconstruct(G,C,W)
    return W

if __name__=='__main__':
    from mixed_core import planar,families,solve_core
    from itertools import product
    import time,random
    s=Counter();t=time.monotonic();ng=np.random.default_rng(917)
    for n in (6,8,10,12):
        for G in planar(n):
            for C in families(G):
                D=core(G,C)
                if D is None:continue
                for ph in product((0,1),repeat=len(C)-1):
                    ph=(0,)+ph
                    good=False
                    for opt in product(*D[3]):
                        for col in product((0,1),repeat=len(opt)):
                            if len(traced_core(C,ph,opt,sum((1<<j) for j,z in enumerate(col) if z)))==1 and len(traced_core(C,ph,opt,sum((1<<j) for j,z in enumerate(col) if not z)))==1:good=True;break
                        if good:break
                    W=solve(G,C,ph,ng,attempts=6,stats=s)
                    assert (W is not None)==good,(G,C,ph,W,good)
                    s['feasible' if good else 'infeasible']+=1
        print(n,s,'seconds',time.monotonic()-t,flush=True)

def solve_modes(C,choices,phase,modes,rng=None,attempts=4):
    """Allowed modes (color, fixed twist); color2 is an inactive band.
    All mandatory selections one per original group via complement gadget."""
    opts,R,h=prepare(C,choices,phase);m=len(opts)
    slots=[[],[]];skips=[];labels=[];groups=[[] for _ in choices]
    for i,(g,j,*_) in enumerate(opts):
        for color,tw in modes(g,j):
            q=len(labels);labels.append((g,j,color,tw));groups[g].append(q)
            if color==2:skips.append(q)
            else:slots[color].append((i,q,tw))
    if any(not g for g in groups):return None
    # Reference dummy indices are mandatory in first matrix.
    out_n=len(labels);forcedA=0
    for c in range(2):
        for i in range(h):
            slots[c].append((m+i,out_n,False));forcedA|=1<<out_n;out_n+=1
    A=[0]*out_n;B=[0]*out_n
    for L in slots:
        for i,j,tw in L:
            A[j]=sum(1<<b for a,b,_ in L if R[i]>>a&1)^((1<<j) if tw else 0)
    for j in skips:A[j]=1<<j
    n=out_n
    for ids in groups:
        for v in ids[:-1]:
            A.append(0);B.append((1<<v)|(1<<ids[-1]));B[v]|=1<<n;B[ids[-1]]|=1<<n;n+=1
    forcedB=sum(1<<j for j in range(out_n,n))
    if n>=256:return None
    X=witness(A,B,forcedA=forcedA,forcedB=forcedB,attempts=attempts,rng=rng)
    if X is None:return None
    S=((1<<n)-1)^X;out=[None]*len(groups)
    for q,(g,j,c,tw) in enumerate(labels):
        if S>>q&1:
            assert out[g] is None;out[g]=(j,c,tw)
    assert None not in out
    actual=tuple(choices[g][j] for g,(j,c,tw) in enumerate(out));twisted={g for g,(j,c,tw) in enumerate(out) if tw}
    for c in (0,1):
        M=sum(1<<g for g,(j,z,tw) in enumerate(out) if z==c)
        assert len(traced_core(C,phase,actual,M,twisted=twisted))==1
    return actual,out

def robust_whole_fixed(G,C,outer,children,e,q0,stats,rng=None):
    """All connector pair choices and ordinary assignment in one algebraic pass per phase.
    Return compact exact forced-packing cert or None (inconclusive if random miss)."""
    from forced_circuit_packing import cap_qtype,pack
    from mixed_core import graph
    from itertools import product
    cap=cap_qtype(G,C,outer,e,q0)
    if cap is None:return None
    ci,p,qt=cap;D=core(G,C)
    if D is None or not set(children)<=D[0]:return None
    S,mix,comps,choices=D;n,adj=graph(G);ch=set(children);K=len(C)
    egrp=next((g for g,L in enumerate(choices) if any(outer in o[:2] for o in L)),None)
    if qt==0 and egrp is None:return None
    third=next(v for v,i in adj[outer] if tuple(sorted((outer,v))) not in mix)
    def mode(g,j):
        u,v,path=choices[g][j];flex=u in ch or v in ch
        if qt==0 and g==egrp:
            return [(2,False)] if outer in (u,v) else []
        if outer in (u,v):
            if flex:return [(0,False),(2,False)]
            return [(0,qt==1)]
        red=g==egrp and any(third in G[i] for i in path)
        L=[(c,False) for c in (0,1) if not red or c==1]
        if flex:L.append((2,False))
        return L
    if rng is None:rng=np.random.default_rng(917)
    for ph in product((0,1),repeat=K-1):
        phase=list(ph);phase.insert(ci,p);phase=tuple(phase);stats['calls']+=1
        w=solve_modes(C,choices,phase,mode,rng)
        if w is None:continue
        opt,sel=w;stats['found']+=1
        e0=next((i for i,(u,v,path) in enumerate(opt) if outer in (u,v)),None)
        req=None if e0 is not None else next((g for g,(u,v,path) in enumerate(opt) if any(third in G[i] for i in path)),None)
        F=[i for i,(u,v,_) in enumerate(opt) if not (u in ch or v in ch) and not(i==e0 and qt==0)];A=[i for i in range(len(opt)) if i not in F and not(i==e0 and qt==0)]
        b=sum(1<<j for j,i in enumerate(F) if sel[i][1]==1);tw=[j for j,i in enumerate(F) if i==e0 and qt==1];fo=[opt[i] for i in F]
        red=traced_core(C,phase,fo,b,twisted=tw);blue=traced_core(C,phase,fo,((1<<len(F))-1)^b,twisted=tw)
        rr={x[1]:i for i,c in enumerate(red) for x in c if x[0]=='R'};bb={x[1]:i for i,c in enumerate(blue) for x in c if x[0]=='R'}
        groups=[]
        for i in A:
            u,v,_=opt[i];groups.append((None if i==e0 else (rr[u],rr[v]),None if i==req else (bb[u],bb[v])))
        z=pack(len(red),len(blue),groups);assert z is not None
        return dict(mixed=C,phase=phase,opts=opt,forced=F,forced_red=b,twisted=tw,flexible=A,tree=[(A[g],c) for g,c in z],outer_edge=e0,outer_type=qt,required_red=req)
    return None
