"""Exact alphabet-symmetry quotient of lifted balanced de Bruijn flow.
An alphabet permutation acts affinely on potentials if lower bounds change
by a coboundary. Select entire edge orbits, enforcing label and vertex
orbit flow. Exact expanded connectivity checked; symmetric restriction only.
"""
import itertools,sys,time,json,numpy as np
from collections import defaultdict,Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbbox_general import graph,offsets

def lower_matrix(k,n,T):
    L=np.zeros((k,k),dtype=int)
    for a in range(1,k):L[a,0]=-n
    for a in range(1,k):
        for b in range(1,k):
            if a!=b:L[a,b]=int(T[a-1,b-1])-n
    return L

def affine(k,n,T,g):
    L=lower_matrix(k,n,T)
    d=np.array([L[g[a],g[0]]-L[a,0]for a in range(k)])
    if any(L[g[a],g[b]]!=L[a,b]+d[a]-d[b] for a in range(k)for b in range(k)):return None
    return d

def orbitmap(p):
    ids=[-1]*len(p);O=[]
    for x in range(len(p)):
        if ids[x]>=0:continue
        q=[];v=x
        while ids[v]<0:ids[v]=len(O);q.append(v);v=p[v]
        assert v==x;O.append(q)
    return ids,O

def solve(k,n,T,g,budget):
    d=affine(k,n,T,g)
    if d is None:return None,'not invariant',[]
    V,E=graph(k,n,T);L=k**n;H=k**(n-1)
    ix={v:i for i,v in enumerate(V)}
    def relab(x,n):
        s=0
        for j in range(n):
            s=k*s+g[(x//k**(n-1-j))%k]
        return s
    def mapv(v):
        x,h=v;P=np.array([0]+[-a for a in x]);Q=np.zeros(k,dtype=int)
        for a in range(k):Q[g[a]]=P[a]+d[a]
        z=(tuple(int(Q[0]-Q[a])for a in range(1,k)),relab(h,n-1))
        return ix.get(z,-1)
    pv=[mapv(v)for v in V]
    if -1 in pv or len(set(pv))!=len(V):return None,'vertex symmetry fail',[]
    ei={(a,b,l,z):i for i,(a,b,l,z)in enumerate(E)}
    pe=[ei.get((pv[a],pv[b],relab(l,n),g[z]),-1)for a,b,l,z in E]
    if -1 in pe or len(set(pe))!=len(E):return None,'edge symmetry fail',[]
    vo,VO=orbitmap(pv);eo,EO=orbitmap(pe);lo,LO=orbitmap([relab(l,n)for l in range(L)])
    print('quotient',len(V),len(E),L,'->',len(VO),len(EO),len(LO),'affine',d.tolist(),flush=True)
    # General nonfree actions allowed: each orbit may cover a label more than
    # once. Such orbit forbidden. At each original vertex, orbit contribution
    # counted exactly, so mixed stabilizers are handled without assumptions.
    inc=[[]for _ in V];out=[[]for _ in V];lab=[[]for _ in range(L)]
    C=[];pool=IDPool(start_from=len(EO)+1);expr=[eo[i]+1 for i in range(len(E))]
    for i,(a,b,l,z)in enumerate(E):
        inc[b].append(expr[i]);out[a].append(expr[i]);lab[l].append(expr[i])
    for o in LO:
        ls=lab[o[0]]
        if not ls:return None,'missing label orbit',[]
        C+=CardEnc.equals(ls,1,vpool=pool,encoding=EncType.seqcounter).clauses
    for o in VO:
        a=Counter(inc[o[0]]);b=Counter(out[o[0]]);co=a&b;a-=co;b-=co
        aa=list(a.elements());bb=list(b.elements())
        if aa or bb:C+=CardEnc.equals(aa+[-x for x in bb],len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    cuts=0;stats=[len(V),len(E),len(VO),len(EO),len(LO),len(C)]
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);r=S.solve_limited()
            if r is not True:return None,'UNSAT'if r is False else 'CAP',stats+[cuts,S.accum_stats()['conflicts']]
            mod=set(S.get_model());selected=[i for i,x in enumerate(expr)if x in mod]
            assert len(selected)==L and len({E[i][2]for i in selected})==L
            adj=defaultdict(list);und=defaultdict(set)
            for i in selected:a,b,l,z=E[i];adj[a].append(i);und[a].add(b);und[b].add(a)
            rem=set(und);parts=[]
            while rem:
                q=[next(iter(rem))];rem.remove(q[0])
                for v in q:
                    for u in und[v]:
                        if u in rem:rem.remove(u);q.append(u)
                parts.append(set(q))
            if len(parts)==1:
                stack=[(0,None)];word=[]
                while stack:
                    v,z=stack[-1]
                    if adj[v]:i=adj[v].pop();a,b,l,c=E[i];stack.append((b,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:n-1]
                assert len(w)==L and len({tuple(ww[i:i+n])for i in range(L)})==L
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return w,'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            for A in parts:
                if 0 in A:continue
                internal=set();outgoing=set()
                for i,(a,b,l,z)in enumerate(E):
                    if a in A:(internal if b in A else outgoing).add(expr[i])
                for x in internal:S.add_clause([-x]+list(outgoing))
                cuts+=1
    return None,'CAP',stats+[cuts,budget]
if __name__=='__main__':
    for n,k in [(3,5),(3,7),(3,9),(4,5),(4,7)]:
        g=[(a+1)%k for a in range(k)]
        # sign-symmetric cyclic interval offsets; choose a representative
        # positive lower triangle from antisymmetric n-offset circular colors
        for mode in ['anchorcyclic','order','circulant']:
            T=offsets(k,n,mode);st=time.perf_counter();w,r,stats=solve(k,n,T,g,50000)
            print(n,k,mode,r,stats,'sec',round(time.perf_counter()-st,4),flush=True)
            if w:json.dump({'T':T.tolist(),'word':w},open(f'dbflow-symmetry-{n}-{k}.json','w'));break
