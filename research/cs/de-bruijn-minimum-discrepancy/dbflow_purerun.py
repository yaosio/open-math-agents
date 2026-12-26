"""Hall/anchor-SCC and exact parity consequences, then a compact SAT encoding
with per-vertex flow equality as a single cardinality constraint."""
import sys,time,json,itertools,numpy as np
from collections import defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_hall import prune,classdata,graph
from dbflow_parity import parity

def preprocess(V,E,k,n,verbose=False):
    old=len(E);totalforced=0;iters=0
    while True:
        iters+=1
        pr,r,_=prune(V,E,k,n)
        if pr is None:return None,r
        V,E=pr
        pe,r,rank=parity(V,E,k,n)
        if pe is None:return None,r
        forced,groups=pe
        false={a for a,s in forced if not s};true={a for a,s in forced if s}
        cls={i:(i,False) for i in range(len(E))}
        for i,j,s in groups:cls[i]=(j,s)
        lab=defaultdict(list)
        for i,e in enumerate(E):lab[e[2]].append(i)
        for xs in lab.values():
            buckets=defaultdict(list)
            for i in xs:buckets[cls[i]].append(i)
            for bs in buckets.values():
                if len(bs)>1:false.update(bs)
            pol=defaultdict(set)
            for i in xs:
                r,s=cls[i];pol[r].add(s)
            both=[r for r,v in pol.items()if len(v)==2]
            if len(both)>1:return None,'multiple-parity-complements'
            if both:false.update(i for i in xs if cls[i][0]!=both[0])
            tt=[i for i in xs if i in true]
            if len(tt)>1:return None,'multiple-forced-label'
            if tt:false.update(i for i in xs if i!=tt[0])
        # propagate forced bits across equivalence classes
        facts={}
        for i,v in itertools.chain(((i,False)for i in false),((i,True)for i in true)):
            r,s=cls[i];v^=s
            if r in facts and facts[r]!=v:return None,'parity-class-conflict'
            facts[r]=v
        for i,(r,s)in cls.items():
            if r in facts:
                if facts[r]^s:true.add(i)
                else:false.add(i)
        if true&false:return None,'forced-conflict'
        if verbose:print('preprocess',iters,'edges',len(E),'false',len(false),'true',len(true),'classes',len(groups),flush=True)
        if not false:return (V,E,cls,true,iters,old), 'ok'
        totalforced+=len(false);E=[e for i,e in enumerate(E)if i not in false]

def solve(k,n,V,E,budget=100000,verbose=False,T=None):
    D,r=preprocess(V,E,k,n,verbose)
    if D is None:return None,r,[]
    V,E,cls,true,preits,old=D
    reps={r for r,s in cls.values()};idx={r:i+1 for i,r in enumerate(sorted(reps))}
    expr=[(-idx[r]if s else idx[r]) for r,s in cls.values()]
    pool=IDPool(start_from=len(idx)+1);cla=[];M=len(E);L=k**n
    ein=[[]for _ in V];eout=[[]for _ in V];lab=[[]for _ in range(L)]
    for i,(a,b,l,c)in enumerate(E):ein[b].append(expr[i]);eout[a].append(expr[i]);lab[l].append(expr[i])
    for i in true:cla.append([expr[i]])
    for ls in lab:
        if not ls:return None,'missing',[]
        cla+=CardEnc.equals(ls,1,vpool=pool,encoding=EncType.seqcounter).clauses
    # pairing flow equality: sum(ins)+sum(not outs)=len(outs). Cancel
    # literals on opposite sides first to shrink the cardinality.
    from collections import Counter
    for ii,oo in zip(ein,eout):
        A=Counter(ii);B=Counter(oo);com=A&B;A-=com;B-=com
        aa=list(A.elements());bb=list(B.elements());ll=aa+[-b for b in bb]
        if not ll:continue
        cla+=CardEnc.equals(ll,len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    # Every maximal n-run of a is unavoidable. Its entire potential path
    # is uniquely pinned by the pure-run endpoints; only the preceding
    # history can vary. Explicitly select one of those short edge paths.
    if T is not None:
        edgeout=[{}for _ in V]
        for j,(a,b,l,z) in enumerate(E):edgeout[a][z]=j
        paths=0
        for a in range(k):
            x0=tuple(0 for _ in range(k-1)) if a==0 else tuple(n if b==a else int(T[a-1,b-1]) for b in range(1,k))
            opts=[]
            for v,(x,hist) in enumerate(V):
                if x!=x0 or hist%k==a:continue
                q=v;js=[]
                for _ in range(n):
                    j=edgeout[q].get(a)
                    if j is None:break
                    js.append(j);q=E[j][1]
                if len(js)!=n:continue
                z=pool.id();opts.append(z);paths+=1
                for j in js:cla.append([-z,expr[j]])
            if not opts:return None,'missing pure path',[a]
            cla+=CardEnc.equals(opts,1,vpool=pool,encoding=EncType.seqcounter).clauses
        if verbose:print('pure run path choices',paths,flush=True)
    stats=[old,M,len(idx),len(cla),preits]
    if verbose:print('SAT instance',stats,flush=True)
    cuts=0
    with Solver(name='cadical195',bootstrap_with=cla) as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts'])
            ok=S.solve_limited()
            if ok is not True:return None,'UNSAT'if ok is False else 'CAP',stats+[cuts,S.accum_stats()['conflicts']]
            model=set(S.get_model());chosen=[i for i,x in enumerate(expr)if x in model]
            assert len(chosen)==L
            adj=defaultdict(list);und=defaultdict(set)
            for i in chosen:a,b,l,c=E[i];adj[a].append(i);und[a].add(b);und[b].add(a)
            rem=set(und);parts=[]
            while rem:
                q=[next(iter(rem))];rem.remove(q[0])
                for v in q:
                    for u in und[v]:
                        if u in rem:rem.remove(u);q.append(u)
                parts.append(set(q))
            if len(parts)==1:
                stack=[(next(iter(adj)),None)];w=[]
                while stack:
                    v,z=stack[-1]
                    if adj[v]:i=adj[v].pop();a,b,l,c=E[i];stack.append((b,c))
                    else:
                        stack.pop()
                        if z is not None:w.append(z)
                w=w[::-1];ww=w+w[:n-1]
                assert len(w)==L and len({tuple(ww[i:i+n])for i in range(L)})==L
                for a,b in itertools.combinations(range(k),2):
                    s=lo=hi=0
                    for x in w:s+=(x==a)-(x==b);lo=min(lo,s);hi=max(hi,s)
                    assert s==0 and hi-lo<=n
                return w,'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            for C in parts:
                if 0 in C:continue
                internal=[];out=[]
                for i,(a,b,l,c)in enumerate(E):
                    if a in C:
                        (internal if b in C else out).append(expr[i])
                for e in set(internal):S.add_clause([-e]+list(set(out)))
                cuts+=1
    return None,'CAP',stats+[cuts,budget]


if __name__=='__main__':
    from dbbox_general import offsets
    n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);cases=[]
    if n==3:
        for code in (6,5,10,21,1047,1,0):cases.append((str(code),classdata(k,n,code)))
    else:
        for g in [(1,1,1,1),(1,1,2),(1,2,1),(2,1,1),(2,2),(1,3),(3,1),(4,)]:
            if sum(g)!=k-1:continue
            lev=[j for j,a in enumerate(g)for _ in range(a)];T=np.zeros((k-1,k-1),dtype=np.int8)
            for a,b in itertools.permutations(range(k-1),2):T[a,b]=0 if lev[a]<lev[b]else n if lev[a]>lev[b]else n//2
            cases.append((str(g),T))
    for mode in ['anchorcyclic','order']:cases.append((mode,offsets(k,n,mode)))
    st=time.perf_counter()
    for name,T in cases:
        V,E=graph(k,n,T);w,r,stats=solve(k,n,V,E,budget,True,T)
        print(n,k,name,r,stats,'seconds',round(time.perf_counter()-st,3),flush=True)
        if w:json.dump({'T':T.tolist(),'word':w},open(f'dbflow-purerun-{n}-{k}.json','w'));break
        if time.perf_counter()-st>150:break
