"""Verify compact forced-circuit certificates and construct responses to random actual child sets.
The spanning-tree argument proves all child sets, not the random check alone.
"""
import json,glob,random,time
from collections import Counter
from mixed_core import graph,core,reconstruct
from core_ribbon import traced_core
from atom_cegis import states,match,norm
from forced_circuit_packing import cap_qtype

def concrete(G,outer,children,e,q0,X,omit):
    n,A=graph(G);C=tuple(map(tuple,X['mixed']));phase=tuple(X['phase']);opt=tuple((u,v,tuple(p)) for u,v,p in X['opts']);D=core(G,C);assert D is not None and len(opt)==len(D[3]);assert all(a in q for a,q in zip(opt,D[3]));assert set(children)|{outer}<=D[0]
    ci,ph,qt=cap_qtype(G,C,outer,e,q0);assert phase[ci]==ph and qt==X['outer_type'];e0=X['outer_edge'];F=X['forced'];R=X['flexible'];assert set(F)|set(R)|({e0} if qt==0 else set())==set(range(len(opt)))
    # Every remaining connector has at least one flexible endpoint; all first-fixed ones have none.
    assert all(any(u in children for u in opt[i][:2]) for i in R)
    assert all(not any(u in children for u in opt[i][:2]) for i in F)
    if e0 is not None:assert outer in opt[e0][:2]
    if qt==0:assert e0 is not None
    colors=[1]*len(opt)
    for j,i in enumerate(F):colors[i]=(X['forced_red']>>j)&1
    for i,c in X['tree']:colors[i]=int(c==0)
    if e0 is not None:colors[e0]=0
    # Color actual doubled paths and terminal excursions, ignoring virtual circuit connectivity.
    M=reconstruct(G,C,(opt,tuple(colors),phase),require_connected=False,outer_blue=outer if e0 is None else None)
    N=[sorted((v,i) for v,i in a) for a in A];options={};chosen={};children=list(children);common={}
    for v in range(n):
        mask=sum(((M[i]>>z)&1)<<(j+3*z) for j,(_,i) in enumerate(N[v]) for z in (0,1))
        if v==outer:
            mi=(e[0],e[1]+3);assert mask==sum(1<<x for x in mi);q=list(match(sorted(set(range(6))-set(mi))))[q0];options[v]={qt:(mask,(),(mi,),q,-1,-1)};continue
        child=v in children;vs=states(child,omit[children.index(v)] if child else ());L=[s for s in vs if s[0]==mask];assert L
        if v not in D[0]:assert not child;chosen[v]=L[0];continue
        c=next(j for j,(_,i) in enumerate(N[v]) if M[i] in (0,3));common[v]=c
        def typ(s):
            ma=s[2] if len(s[2])==2 else s[3]
            if (c,c+3) in ma:return 0
            return 2 if all((a<3)==(b<3) for a,b in ma) else 1
        options[v]={typ(s):s for s in L}
    active=[0,0];tw=set();fixed=set()
    for j,i in enumerate(F):
        u,v,_=opt[i];fixed.add(i);a=next(iter(options[u]));b=next(iter(options[v]));assert a and b
        chosen[u]=options[u][a];chosen[v]=options[v][b];active[colors[i]]|=1<<i
        if a!=b:tw.add(i)
    assert set(fixed)==set(F)
    def circles(col):return traced_core(C,phase,opt,active[col],twisted=tw)
    for i,unused in X['tree']:
        assert i in R
        u,v,_=opt[i];a=next(t for t in options[u] if t);b=next(t for t in options[v] if t);chosen[u]=options[u][a];chosen[v]=options[v][b];old=len(circles(colors[i]));active[colors[i]]|=1<<i
        if a!=b:tw.add(i)
        assert len(circles(colors[i]))==old-1;fixed.add(i)
    assert len(circles(0))==len(circles(1))==1
    for i,(u,v,_) in enumerate(opt):
        if i in fixed:continue
        a,b=None,None
        if 0 in options[u] and any(options[v]):a=0;b=next(t for t in options[v] if t)
        elif 0 in options[v] and any(options[u]):a=next(t for t in options[u] if t);b=0
        else:
            col=colors[i];active[col]|=1<<i
            for aa in options[u]:
                for bb in options[v]:
                    if aa!=bb:tw.add(i)
                    else:tw.discard(i)
                    if len(circles(col))==1:a,b=aa,bb;break
                if a is not None:break
            assert a is not None
        chosen[u]=options[u][a];chosen[v]=options[v][b]
    for v in D[0]:
        if v not in chosen:chosen[v]=options[v][next(t for t in options[v] if t)]
    # Independently check the local response network as two circuits, including outer closure.
    assert len(chosen)==n;net=[[] for _ in range(6*n)]
    def add(u,v):net[u].append(v);net[v].append(u)
    for v,state in chosen.items():
        for a,b in state[2]+state[3]:add(6*v+a,6*v+b)
    for u,v in G:
        a=next(i for i,(w,_) in enumerate(N[u]) if w==v);b=next(i for i,(w,_) in enumerate(N[v]) if w==u)
        for z in range(2):
            i=a+3*z;j=b+3*z;assert (chosen[u][0]>>i)&1==(chosen[v][0]>>j)&1;add(6*u+i,6*v+j)
    seen=set();cc=[]
    for u in range(6*n):
        assert len(net[u])==2
        if u in seen:continue
        q=[u];seen.add(u)
        for v in q:
            for w in net[v]:
                if w not in seen:seen.add(w);q.append(w)
        cc.append(q)
    assert len(cc)==2
    return True
if __name__=='__main__':
    st=time.monotonic();rng=random.Random(917);S=Counter()
    for f in glob.glob('prism-hamilton/notes/*-forced.json'):
        for row in json.load(open(f)):
            assert row['bad'] is None
            G=row['edges'];children=row['children']
            for e,q,X in row['cert']:
                for _ in range(12):
                    om=[[rng.randrange(3) for j in range(3)] for i in children];concrete(G,0,children,e,q,X,om);S['constructed']+=1
                S['certificates']+=1
            S['orbits']+=1
    print('Forced packing constructive replay',S,'seconds',time.monotonic()-st)
