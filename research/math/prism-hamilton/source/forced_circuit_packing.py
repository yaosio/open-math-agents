"""Exact flexible-band extension test after fixing ordinary bands.
Compact robust certificates independent of actual child omission choices.
"""
from collections import deque,Counter
from itertools import combinations,product,permutations
from core_ribbon import traced_core
from mixed_core import graph,core,even_cycles,planar,families
import time,json,sys

def pack(R,B,groups):
    # each group = (red initial circuit pair or None, blue pair or None)
    target=R+B-2;E=[];by=[[] for _ in groups]
    for g,pp in enumerate(groups):
        for col,p in enumerate(pp):
            if p is None:continue
            a,b=p;v=((1<<a)^(1<<b))<<(R if col else 0)
            if not v:continue
            by[g].append(len(E));E.append((g,col,v))
    I=set()
    while len(I)<target:
        cur=sorted(I);basis={}
        for i,e in enumerate(cur):
            x=E[e][2];w=1<<i
            while x:
                j=x.bit_length()-1
                if j not in basis:basis[j]=(x,w);break
                b,c=basis[j];x^=b;w^=c
            assert x
        used={E[e][0] for e in I};src=[e for e,(g,_,_) in enumerate(E) if g not in used];prev={e:None for e in src};q=deque(src);sink=None
        while q:
            e=q.popleft();g,col,x=E[e]
            if e in I:nxt=(f for f in by[g] if f not in I)
            else:
                w=0
                while x:
                    j=x.bit_length()-1
                    if j not in basis:break
                    b,c=basis[j];x^=b;w^=c
                if x:sink=e;break
                nxt=(cur[p] for p in range(len(cur)) if w>>p&1)
            for f in nxt:
                if f not in prev:prev[f]=e;q.append(f)
        if sink is None:return None
        path=[];e=sink
        while e is not None:path.append(e);e=prev[e]
        I.symmetric_difference_update(path)
    ans=[E[e][:2] for e in I]
    # independent tree validation on each initial circuit graph
    for col,n in ((0,R),(1,B)):
        P=list(range(n));cnt=0
        def rt(x):
            while P[x]!=x:x=P[x]
            return x
        for g,z in ans:
            if z!=col:continue
            a,b=map(rt,groups[g][z]);assert a!=b;P[a]=b;cnt+=1
        assert cnt==n-1 and len({rt(v) for v in range(n)})==1
    assert len({g for g,_ in ans})==len(ans);return ans

def spanning_factors(G):
    n,A=graph(G);E=list(G)
    def rec(mask,M):
        if mask==0:
            N=[[] for _ in range(n)]
            for i,(u,v) in enumerate(E):
                if M>>i&1:continue
                N[u].append(v);N[v].append(u)
            assert all(len(x)==2 for x in N);S=set();C=[]
            for a in range(n):
                if a in S:continue
                c=[a];S.add(a);u=a;prev=-1
                while True:
                    v=next(v for v in N[u] if v!=prev)
                    if v==a:break
                    assert v not in S;S.add(v);c.append(v);prev,u=u,v
                if len(c)%2:return
                C.append(tuple(c))
            yield tuple(C);return
        i=(mask&-mask).bit_length()-1
        for j,e in A[i]:
            if mask>>j&1:yield from rec(mask^(1<<i)^(1<<j),M|(1<<e))
    yield from rec((1<<n)-1,0)

def cap_qtype(G,C,outer,exit_pair,q0):
    n,A=graph(G);N=sorted(v for v,e in A[outer]);a,b=(N[i] for i in exit_pair);idx=next(j for j,c in enumerate(C) if outer in c);c=C[idx];i=c.index(outer)
    if {a,b}!={c[i-1],c[(i+1)%len(c)]}:return None
    p=((0 if c[(i+1)%len(c)]==a else 1)-i)%2
    third=next(j for j in range(3) if j not in exit_pair);mi=(exit_pair[0],exit_pair[1]+3);a,b,c,d=sorted(set(range(6))-set(mi));qs=[((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))];Q=qs[q0]
    t=0 if (third,third+3) in Q else 2 if all((x<3)==(y<3) for x,y in Q) else 1
    return idx,p,t

def solve_fixed(G,C,outer,children,e,q0,stats,polynomial=False,exact_fallback=True):
    cap=cap_qtype(G,C,outer,e,q0)
    if cap is None:return None
    ci,phase0,qt=cap;D=core(G,C)
    if D is None or not set(children)<=D[0]:return None
    S,mix,comps,choices=D;K=len(C);flexset=set(children)
    for opt in product(*choices):
        e0=next((j for j,(u,v,_) in enumerate(opt) if outer in (u,v)),None)
        if qt==0 and e0 is None:continue
        required_red=None
        if e0 is None:
            # If the outer stub is the third edge at a through-path vertex,
            # its forced blue excursion requires that connector to be red.
            _,adj=graph(G);third=next(v for v,i in adj[outer] if tuple(sorted((outer,v))) not in mix)
            assert third not in S
            for g,(u,v,path) in enumerate(opt):
                if any(third in G[i] for i in path):required_red=g;break
        F=[i for i,(u,v,_) in enumerate(opt) if not (u in flexset or v in flexset) and not(i==e0 and qt==0)]
        A=[i for i,(u,v,_) in enumerate(opt) if i not in F and not(i==e0 and qt==0)]
        fo=[opt[i] for i in F];twisted=[j for j,i in enumerate(F) if i==e0 and qt==1]
        for phase_rest in product((0,1),repeat=K-1):
            phase=list(phase_rest);phase.insert(ci,phase0);phase=tuple(phase)
            candidates=range(1<<len(F))
            if polynomial and len(opt)+2*(K-1)<256:
                from flexible_ribbon import solve as polynomial_witness
                import numpy as np
                st=polynomial_witness(C,opt,A,force_red=() if required_red is None else (required_red,),
                   force_blue=() if e0 is None or qt==0 else (e0,),
                   force_unused=(e0,) if qt==0 else (),
                   fixed_twist=(e0,) if e0 in F and qt==1 else (),
                   phase=phase,attempts=4,rng=np.random.default_rng(917))
                stats['polynomial_calls']+=1
                if st is not None:
                    stats['polynomial_found']+=1;bits0=sum(1<<j for j,i in enumerate(F) if i in st[0])
                    candidates=(bits0,)
                elif not exact_fallback:candidates=()
            for bits in candidates:
                # Red=1; outer matching edge blue (=0) if forced.
                if e0 in F and bits>>F.index(e0)&1:continue
                if required_red in F and not bits>>F.index(required_red)&1:continue
                stats['forced_assignments']+=1
                red=traced_core(C,phase,fo,bits,twisted=twisted);blue=traced_core(C,phase,fo,((1<<len(F))-1)^bits,twisted=twisted)
                rr={x[1]:i for i,c in enumerate(red) for x in c if x[0]=='R'};bb={x[1]:i for i,c in enumerate(blue) for x in c if x[0]=='R'}
                groups=[]
                for i in A:
                    u,v,_=opt[i];groups.append((None if i==e0 else (rr[u],rr[v]),None if i==required_red else (bb[u],bb[v])))
                if len(A)<len(red)+len(blue)-2:continue
                res=pack(len(red),len(blue),groups)
                if res is not None:return dict(mixed=C,phase=phase,opts=opt,forced=F,forced_red=bits,twisted=twisted,flexible=A,tree=[(A[g],c) for g,c in res],outer_edge=e0,outer_type=qt,required_red=required_red)
                if polynomial and isinstance(candidates,tuple):raise AssertionError("polynomial witness failed exact packing replay")
    return None

def robust(G,outer,children,stats):
    FF=list(spanning_factors(G));cert=[];fallback=None
    # Prefer factors minimizing ordinary/ordinary matching connectors.
    # General nonspanning mixed families may be added as needed.
    for e in combinations(range(3),2):
        for q0 in range(3):
            x=None
            for C in FF:
                x=solve_fixed(G,C,outer,children,e,q0,stats)
                if x:break
            if x is None:
                if fallback is None:
                    n,_=graph(G);fallback=[C for C in families(G) if sum(map(len,C))<n and set(children)|{outer}<={v for c in C for v in c}]
                    fallback.sort(key=lambda C:sum(map(len,C))-2*len(C))
                for C in fallback:
                    x=solve_fixed(G,C,outer,children,e,q0,stats)
                    if x:break
            if x is None:return None,(e,q0)
            cert.append((e,q0,x))
    return cert,None
if __name__=='__main__':
    from atom_cegis import cube_orbits
    for atom in ('K4','cube'):
        G=list(combinations(range(4),2)) if atom=='K4' else [(u,u^(1<<i)) for u in range(8) for i in range(3) if u<(u^(1<<i))];n=1+max(max(e) for e in G);st=time.monotonic()
        for k in range(n):
            rows=[];S=Counter()
            C=[(tuple(range(1,k+1)),1)] if atom=='K4' else cube_orbits(k)
            for children,orb in C:
                cert,bad=robust(G,0,children,S);S['orbits']+=1;S['pass']+=bad is None
                rows.append(dict(atom=atom,children=children,edges=G,cert=cert,bad=bad,orbit=orb))
            print(atom,k,S,'sec',time.monotonic()-st,flush=True)
            if len(sys.argv)>1:json.dump(rows,open(sys.argv[1]+f'/{atom}-{k}-forced.json','w'))
