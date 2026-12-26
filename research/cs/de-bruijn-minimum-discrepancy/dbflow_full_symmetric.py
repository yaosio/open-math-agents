"""Full S_k-invariant lifted flow in the even-order symmetric difference box.
Each equality-pattern label is assigned an embedding; unused letters must
have equal potential to avoid covering labels multiple times. Thus for fixed
n and k>n, candidate choices are independent of alphabet size; flow
multiplicities at quotient vertices are computed exactly by orbit/stabilizer.
"""
import itertools,math,sys,time,json
from collections import Counter,defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def patterns(n,k):
    def rec(p,r):
        if len(p)==n:yield tuple(p);return
        for a in range(min(r+1,k)):
            yield from rec(p+[a],max(r,a+1))
    yield from rec([],0)

def canon(Y,h):
    used=list(dict.fromkeys(h));unused=sorted((a for a in range(len(Y))if a not in used),key=lambda a:Y[a])
    p=used+unused;mp={a:i for i,a in enumerate(p)}
    return (tuple(Y[a]for a in p),tuple(mp[a]for a in h))
def orbit_size(v,k):
    Y,h=v;r=len(set(h));counts=Counter(Y[r:])
    z=math.factorial(k)
    for c in counts.values():z//=math.factorial(c)
    return z
def gen(k,n):
    assert n%2==0;h=n//2
    labels=list(patterns(n,k));V=[];ix={};E=[];keys=[]
    for l,p in enumerate(labels):
        r=max(p)+1;extra=int(k>r);l_orbit=math.prod(range(k-r+1,k+1))
        for vals in itertools.product(range(h+1),repeat=r+extra):
            if min(vals)!=0:continue
            Y=list(vals[:r])+[vals[-1]]*(k-r)
            a=p[-1];Z=Y.copy();Z[a]+=1;mi=min(Z);Z=[v-mi for v in Z]
            if max(Z)>h:continue
            src=canon(Y,p[:-1]);dst=canon(Z,p[1:])
            for v in (src,dst):
                if v not in ix:ix[v]=len(V);V.append(v)
            u,v=ix[src],ix[dst]
            mulout=l_orbit//orbit_size(src,k);mulin=l_orbit//orbit_size(dst,k)
            assert mulout*orbit_size(src,k)==l_orbit and mulin*orbit_size(dst,k)==l_orbit
            E.append((u,v,l,mulout,mulin,tuple(vals),p))
        keys.append((p,r))
    return V,E,labels

def expanded(k,n,E,chosen):
    h=n//2;adj=defaultdict(list);und=defaultdict(set);labels=set()
    for i in chosen:
        _,_,l,_,_,vals,p=E[i];r=max(p)+1
        for a in itertools.permutations(range(k),r):
            q=tuple(a[b]for b in p);assert q not in labels;labels.add(q)
            Y=[vals[-1]]*k
            for j,b in enumerate(a):Y[b]=vals[j]
            src=(tuple(Y),q[:-1]);Z=Y.copy();Z[q[-1]]+=1;mi=min(Z);Z=tuple(v-mi for v in Z)
            dst=(Z,q[1:]);adj[src].append((dst,q[-1]));und[src].add(dst);und[dst].add(src)
    assert len(labels)==k**n
    rem=set(und);parts=[]
    while rem:
        q=[next(iter(rem))];rem.remove(q[0])
        for v in q:
            for u in und[v]:
                if u in rem:rem.remove(u);q.append(u)
        parts.append(set(q))
    return parts,adj

def solve(k,n,budget=50000,all_k=False):
    V,E,L=gen(k,n);M=len(E);lab=[[]for _ in L];inc=[[]for _ in V];out=[[]for _ in V]
    pool=IDPool(start_from=M+1);C=[]
    for i,(a,b,l,u,v,vals,p)in enumerate(E,1):
        lab[l].append(i);out[a]+=[i]*u;inc[b]+=[i]*v
    for row in lab:
        if not row:return None,'missing',[]
        C+=CardEnc.equals(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
    def flow(inc,out):
        for aa,bb in zip(inc,out):
            # repeated literals reflect orbit multiplicities.
            A=Counter(aa);B=Counter(bb);co=A&B;A-=co;B-=co
            a=list(A.elements());b=list(B.elements())
            if a or b:C.extend(CardEnc.equals(a+[-x for x in b],len(b),vpool=pool,encoding=EncType.seqcounter).clauses)
    flow(inc,out)
    if all_k:
        assert k>n
        V1,E1,L1=gen(k+1,n)
        assert [(e[5],e[6])for e in E1]==[(e[5],e[6])for e in E]and L1==L
        inc=[[]for _ in V1];out=[[]for _ in V1]
        for i,(a,b,l,u,v,vals,p)in enumerate(E1,1):out[a]+=[i]*u;inc[b]+=[i]*v
        flow(inc,out)
    stats=[len(V),M,len(L),len(C)];cuts=0
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);r=S.solve_limited()
            if r is not True:return None,'UNSAT'if r is False else 'CAP',stats+[cuts,S.accum_stats()['conflicts']]
            mod=set(S.get_model());chosen=[i-1 for i in range(1,M+1)if i in mod];assert len(chosen)==len(L)
            parts,adj=expanded(k,n,E,chosen)
            if len(parts)==1:
                stack=[(next(iter(adj)),None)];word=[]
                while stack:
                    a,z=stack[-1]
                    if adj[a]:v,c=adj[a].pop();stack.append((v,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:n-1]
                assert len(w)==k**n and len({tuple(ww[i:i+n])for i in range(len(w))})==len(w)
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return {'word':w,'choices':[(E[i][6],E[i][5])for i in chosen]},'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            # Exact but weak: reject disconnected chosen support; can add cuts
            # by expanding all candidate edge orbits, but tiny label universe.
            S.add_clause([-i-1 for i in chosen]);cuts+=1
    return None,'CAP',stats+[cuts,budget]

if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);all_k=bool(int(sys.argv[3]));budget=int(sys.argv[4])if len(sys.argv)>4 else 100000
    t=time.perf_counter();w,r,stats=solve(k,n,budget,all_k)
    print(n,k,'all_k',all_k,r,stats,'sec',round(time.perf_counter()-t,4),flush=True)
    if w:json.dump(w,open(f'dbflow-fullsym-{n}-{k}-{int(all_k)}.json','w'))
