"""S_{k-c} symmetry on ordinary letters, c fixed distinguished symbols incl.
pure-zero anchor. Pair offsets on ordinary pairs are n/2 (even n), specials
may have different bounds. Each label orbit must cover once, forcing all
unused ordinary potentials equal. Fixed-order templates can be tested at two
alphabet sizes to match both affine coefficients of flow constraints."""
import numpy as np,itertools,math,time,json,sys
from collections import Counter,defaultdict
from dbflow_partial_symmetric import patterns,canon,orbit_size
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def makeT(n,k,c,vals):
    # vals for pairs of specials excluding zero, plus special-to-ordinary.
    T=np.zeros((k,k),dtype=int)
    for i in range(1,k):T[i,0]=n
    pairs=list(itertools.combinations(range(1,c),2));ii=0
    for a,b in pairs:T[a,b]=vals[ii];T[b,a]=n-vals[ii];ii+=1
    for a in range(1,c):
        for b in range(c,k):T[a,b]=vals[ii];T[b,a]=n-vals[ii]
        ii+=1
    for a,b in itertools.permutations(range(c,k),2):T[a,b]=n//2
    if any(T[a,b]+T[b,z]<T[a,z]for a,b,z in itertools.permutations(range(1,k),3)):return None
    return T

def gen(k,n,c,T):
    labels=list(patterns(n,k,c));V=[];ix={};E=[]
    for l,p in enumerate(labels):
        r=max(c,max(p)+1);extra=int(k>r);l_orbit=math.prod(range(k-r+1,k-c+1))
        # x0=0; impose difference bounds incrementally.
        def poss(v):
            a=len(v)
            if a==r+extra:yield tuple(v);return
            for x in range(n+1):
                if all(-T[b,a]<=v[b]-x<=n-T[b,a]for b in range(1,a)):
                    yield from poss(v+[x])
        for vals in poss([0]):
            Y=list(vals[:r])+[vals[-1]]*(k-r);a=p[-1];Z=Y.copy()
            if a==0:
                if max(Y)==n:continue
                Z=[0]+[x+1 for x in Y[1:]]
            else:
                if Y[a]==0:continue
                Z[a]-=1
                if any(not (-T[a,b]<=Z[a]-Z[b]<=n-T[a,b])for b in range(1,k)if b!=a):continue
            src=canon(Y,p[:-1],c);dst=canon(Z,p[1:],c)
            for v in (src,dst):
                if v not in ix:ix[v]=len(V);V.append(v)
            u,v=ix[src],ix[dst];mulout=l_orbit//orbit_size(src,k,c);mulin=l_orbit//orbit_size(dst,k,c)
            assert mulout*orbit_size(src,k,c)==l_orbit and mulin*orbit_size(dst,k,c)==l_orbit
            E.append((u,v,l,mulout,mulin,vals,p))
    return V,E,labels

def expanded(k,n,c,E,chosen):
    adj=defaultdict(list);und=defaultdict(set);labels=set()
    for i in chosen:
        _,_,l,_,_,vals,p=E[i];r=max(c,max(p)+1)
        for aa in itertools.permutations(range(c,k),r-c):
            a=tuple(range(c))+aa;q=tuple(a[b]for b in p);assert q not in labels;labels.add(q)
            Y=[vals[-1]]*k
            for j,b in enumerate(a):Y[b]=vals[j]
            src=(tuple(Y),q[:-1]);Z=Y.copy()
            if q[-1]==0:Z=[0]+[x+1 for x in Y[1:]]
            else:Z[q[-1]]-=1
            dst=(tuple(Z),q[1:]);adj[src].append((dst,q[-1]));und[src].add(dst);und[dst].add(src)
    assert len(labels)==k**n
    rem=set(und);parts=[]
    while rem:
        q=[next(iter(rem))];rem.remove(q[0])
        for v in q:
            for u in und[v]:
                if u in rem:rem.remove(u);q.append(u)
        parts.append(set(q))
    return parts,adj

def solve(k,n,c,vals,budget=50000,all_k=False):
    T=makeT(n,k,c,vals)
    if T is None:return None,'triangle',[]
    V,E,L=gen(k,n,c,T);M=len(E);lab=[[]for _ in L];inc=[[]for _ in V];out=[[]for _ in V]
    pool=IDPool(start_from=M+1);C=[]
    for i,(a,b,l,u,v,_,p)in enumerate(E,1):
        lab[l].append(i);out[a]+=[i]*u;inc[b]+=[i]*v
    for row in lab:
        if not row:return None,'missing',[]
        C+=CardEnc.equals(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
    def flow(inc,out):
        for aa,bb in zip(inc,out):
            A=Counter(aa);B=Counter(bb);co=A&B;A-=co;B-=co
            a=list(A.elements());b=list(B.elements())
            if a or b:C.extend(CardEnc.equals(a+[-x for x in b],len(b),vpool=pool,encoding=EncType.seqcounter).clauses)
    flow(inc,out)
    if all_k:
        assert k-c>n
        V1,E1,L1=gen(k+1,n,c,makeT(n,k+1,c,vals))
        assert [(e[5],e[6])for e in E1]==[(e[5],e[6])for e in E]and L1==L
        inc=[[]for _ in V1];out=[[]for _ in V1]
        for i,(a,b,l,u,v,_,p)in enumerate(E1,1):out[a]+=[i]*u;inc[b]+=[i]*v
        flow(inc,out)
    stats=[len(V),M,len(L),len(C)];cuts=0
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);r=S.solve_limited()
            if r is not True:return None,'UNSAT'if r is False else 'CAP',stats+[cuts,S.accum_stats()['conflicts']]
            mod=set(S.get_model());chosen=[i-1 for i in range(1,M+1)if i in mod];assert len(chosen)==len(L)
            parts,adj=expanded(k,n,c,E,chosen)
            if len(parts)==1:
                stack=[(next(iter(adj)),None)];word=[]
                while stack:
                    a,z=stack[-1]
                    if adj[a]:v,x=adj[a].pop();stack.append((v,x))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:n-1];assert len(w)==k**n and len({tuple(ww[i:i+n])for i in range(len(w))})==len(w)
                for a,b in itertools.combinations(range(k),2):
                    y=lo=hi=0
                    for x in w:y+=(x==a)-(x==b);lo=min(lo,y);hi=max(hi,y)
                    assert y==0 and hi-lo<=n
                return {'word':w,'choices':[(E[i][6],E[i][5])for i in chosen],'vals':vals},'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            S.add_clause([-i-1 for i in chosen]);cuts+=1
    return None,'CAP',stats+[cuts,budget]

if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);c=int(sys.argv[3]);all_k=bool(int(sys.argv[4]));budget=int(sys.argv[5])if len(sys.argv)>5 else 50000
    t=time.perf_counter();nvars=(c-1)*c//2
    vv=list(itertools.product(range(n+1),repeat=nvars))
    # Try extreme offsets first; no unsat conclusion for skipped configurations.
    vv.sort(key=lambda a:(sum(min(x,n-x)for x in a),a))
    for vals in vv:
        w,r,stats=solve(k,n,c,vals,budget,all_k)
        print(n,k,c,all_k,vals,r,stats,'sec',round(time.perf_counter()-t,4),flush=True)
        if w:
            json.dump(w,open(f'dbflow-partialbox-{n}-{k}-{c}-{int(all_k)}.json','w'));break
        if time.perf_counter()-t>180:break
