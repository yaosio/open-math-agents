"""Direct cyclic alphabet quotient of integer potential flow, with voltage
on each normalized-history edge. No full lifted graph constructed.
Selected quotient flow expands to k translates per edge. A spanning-tree
voltage gcd tests full lifted connectivity. Exact expanded word verified."""
import sys,itertools,time,json,math
from collections import defaultdict,Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def qgraph(k,n,C,cap=200000):
    # Y_a=P_a+C(a), normalized Y_0=0. Translation of symbols is
    # literal rotation + common gauge; differences bounded by C(b-a).
    L=[[-C[(b-a)%k]for b in range(k)]for a in range(k)]
    U=[[n+L[a][b]for b in range(k)]for a in range(k)]
    def valid(Y):
        return all(L[a][b]<=Y[a]-Y[b]<=U[a][b]for a in range(k)for b in range(a+1,k))
    # history recorded as tuple with first element zero.
    root=(tuple([0]+[C[a]-(n-1)for a in range(1,k)]),(0,)*(n-1))
    assert valid(root[0])
    V=[root];ix={root:0};E=[]
    for i,(Y,h) in enumerate(V):
        if len(V)>cap:return None,None
        for a in range(k):
            if a==0:
                # Only coordinates involving 0 change; others unchanged.
                if any(Y[b]-1 < L[b][0]for b in range(1,k)):continue
                Z=[0]+[Y[b]-1 for b in range(1,k)]
            else:
                if any(Y[a]+1-Y[b]>U[a][b]for b in range(k)if b!=a):continue
                Z=list(Y);Z[a]+=1
            hh=h[1:]+(a,)
            r=hh[0]
            z0=Z[r];Z=tuple(Z[(b+r)%k]-z0 for b in range(k));hh=tuple((b-r)%k for b in hh)
            v=(Z,hh)
            if v not in ix:ix[v]=len(V);V.append(v)
            l=0
            for b in h+(a,):l=l*k+b
            E.append((i,ix[v],l,a,r))
    # quotient root SCC
    inc=[[]for _ in V]
    for a,b,l,z,r in E:inc[b].append(a)
    q=[0];seen={0}
    for b in q:
        for a in inc[b]:
            if a not in seen:seen.add(a);q.append(a)
    ids={v:i for i,v in enumerate(sorted(seen))}
    return [V[v]for v in sorted(seen)],[(ids[a],ids[b],l,z,r)for a,b,l,z,r in E if a in seen and b in seen]

def full_components(k,V,E,chosen):
    N=len(V)*k;adj=defaultdict(list);und=defaultdict(set)
    for i in chosen:
        a,b,l,z,r=E[i]
        for q in range(k):
            u=a*k+q;v=b*k+(q+r)%k
            adj[u].append((v,(z+q)%k));und[u].add(v);und[v].add(u)
    rem=set(und);parts=[]
    while rem:
        q=[next(iter(rem))];rem.remove(q[0])
        for v in q:
            for u in und[v]:
                if u in rem:rem.remove(u);q.append(u)
        parts.append(set(q))
    return parts,adj

def voltage_gcd(k,V,E,chosen):
    adj=defaultdict(list)
    for i in chosen:
        a,b,l,z,r=E[i];adj[a].append((b,r));adj[b].append((a,-r))
    t={};components=0;g=k
    for root in adj:
        if root in t:continue
        components+=1;t[root]=0;q=[root]
        for v in q:
            for u,r in adj[v]:
                if u not in t:t[u]=t[v]+r;q.append(u)
                else:g=math.gcd(g,t[v]+r-t[u])
    return components,g,t

def solve(k,n,C,budget=80000):
    V,E=qgraph(k,n,C)
    if V is None:return None,'graphcap',[]
    H=k**(n-1);M=len(E);lab=[[]for _ in range(H)];inc=[[]for _ in V];out=[[]for _ in V]
    for i,(a,b,l,z,r)in enumerate(E,1):inc[b].append(i);out[a].append(i);lab[l].append(i)
    if any(not x for x in lab):return None,'missing',[len(V),M,H]
    pool=IDPool(start_from=M+1);cla=[]
    for x in lab:cla+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    for a,b in zip(inc,out):
        A=Counter(a);B=Counter(b);co=A&B;A-=co;B-=co
        aa=list(A.elements());bb=list(B.elements())
        if aa or bb:cla+=CardEnc.equals(aa+[-x for x in bb],len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    # Pure zero run: the final 00...0 label leaves anchored root with shift 0.
    # Walk n-1 steps backwards requiring each absolute appended letter zero.
    # Each valid expanded Euler cycle must contain one such pinned path.
    incoming=[[]for _ in V]
    for i,(a,b,l,z,r)in enumerate(E,1):incoming[b].append(i)
    paths=[]
    def back(v,shift,depth,path):
        if depth==0:
            # first appended zero must have been preceded by a nonzero letter
            if (V[v][1][-1]+shift)%k!=0:paths.append(path)
            return
        for i in incoming[v]:
            a,b,l,z,r=E[i-1];q=(shift-r)%k
            if (z+q)%k==0:back(a,q,depth-1,[i]+path)
    for i in lab[0]:
        a,b,l,z,r=E[i-1]
        # pure normalized label has history all zero; only the root
        # is possible in a valid width-n potential.
        if a==0:back(a,0,n-1,[i])
    if not paths:return None,'missing pure path',[len(V),M,H]
    opts=[]
    for path in paths:
        z=pool.id();opts.append(z)
        for i in path:cla.append([-z,i])
    cla+=CardEnc.equals(opts,1,vpool=pool,encoding=EncType.seqcounter).clauses
    # Strengthen the fixed histories ending in long repeated blocks.
    # Every label 0 a^(n-1), a!=0, uniquely occurs up to translation.
    # Explicitly choose one path through its n-1 consecutive output a's.
    nearpaths=0
    for a in range(1,k):
        l=0
        for _ in range(n-1):l=l*k+a
        ps=[]
        def backnear(v,shift,depth,path):
            if depth==0:ps.append(path);return
            for i in incoming[v]:
                u,b,ll,z,r=E[i-1];q=(shift-r)%k
                if (z+q)%k==a:backnear(u,q,depth-1,[i]+path)
        for i in lab[l]:
            u,b,ll,z,r=E[i-1];backnear(u,0,n-2,[i])
        if not ps:return None,'missing near-pure path',[a,len(V),M,H]
        opts=[]
        for path in ps:
            z=pool.id();opts.append(z)
            for i in path:cla.append([-z,i])
        cla+=CardEnc.equals(opts,1,vpool=pool,encoding=EncType.seqcounter).clauses
        nearpaths+=len(ps)
    nlock=0;gates={};frozen=set()
    try:
        data=json.load(open(f'dbfeedback-{n}-{k}.json'))
        assert data['C']==C
        lnext={}
        for cyc,emb in data['orbits']:
            for l,ll in zip(cyc,cyc[1:]+cyc[:1]):lnext[l]=ll
            options=[]
            for i0 in emb:
                path=[i0+1];i=i0
                for ll in cyc[1:]:
                    v=E[i][1]
                    j=next(j for j in out[v]if E[j-1][2]==ll)
                    path.append(j);i=j-1
                assert E[i][1]==E[i0][0]
                options.append(path)
            gate=pool.id();frozen.add(gate);gates[gate]=cyc
            cla.append([-gate]+[x[0]for x in options])
            for x in options:
                for j in x[1:]:cla.append([-gate,-x[0],j])
        nlock=len(frozen)
    except (FileNotFoundError,AssertionError): pass
    print('lock count',nlock,'labels',sum(len(x) for x in gates.values()),flush=True)
    cuts=0;stats=[len(V),M,H,len(cla),len(paths),nearpaths]
    with Solver(name='cadical195',bootstrap_with=cla)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(min(15000,budget-S.accum_stats()['conflicts']));r=S.solve_limited(assumptions=list(frozen))
            if r is False:
                core=S.get_core() if frozen else []
                if not core:return None,'UNSAT',stats+[cuts,S.accum_stats()['conflicts'],nlock,len(frozen)]
                g=min(core,key=lambda g:(len(gates[g]),g));frozen.remove(g)
                print('unsat lock release',len(frozen),'conflicts',S.accum_stats()['conflicts'],flush=True)
                continue
            if r is None:
                if frozen:
                    g=min(frozen,key=lambda g:(len(gates[g]),g));frozen.remove(g)
                    print('cap lock release',len(frozen),'conflicts',S.accum_stats()['conflicts'],flush=True)
                continue
            mod=set(S.get_model());chosen=[i-1 for i in range(1,M+1)if i in mod]
            assert len(chosen)==H
            comp,g,t=voltage_gcd(k,V,E,chosen)
            parts,adj=full_components(k,V,E,chosen) # independent validation of gcd test
            assert (comp==1 and g==1)==(len(parts)==1)
            if len(parts)==1:
                stack=[(0,None)];word=[]
                while stack:
                    v,z=stack[-1]
                    if adj[v]:u,c=adj[v].pop();stack.append((u,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:n-1]
                assert len(w)==k**n and len({tuple(ww[i:i+n])for i in range(len(w))})==len(w)
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return w,'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            for A in parts:
                if 0 in A:continue
                internal=set();outgoing=set()
                for i,(a,b,l,z,r)in enumerate(E,1):
                    for q in range(k):
                        if a*k+q in A:
                            (internal if b*k+(q+r)%k in A else outgoing).add(i)
                for i in internal:S.add_clause([-i]+list(outgoing))
                cuts+=1
    return None,'CAP',stats+[cuts,budget]

def paley(k,n):
    S={a*a%k for a in range(1,k)}
    return [0]+[n//2 if a in S else n-n//2 for a in range(1,k)]

