"""Order induction pilot: balanced (n-1)-order de Bruijn cycles are long
cycles in the n-order de Bruijn graph. Relabel, embed in candidate n-box,
pack disjoint label sets, then optionally lock each packed cycle with gates.
Residual labels and released cycles free. No claim of full order induction."""
import sys,time,json,itertools,numpy as np,random
from collections import defaultdict,Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_hall import graph
from dbflow_hall_sat import preprocess
from dbbox_general import offsets

def labeled_cycle(w,k,n):
    z=w+w[:n-1];a=[]
    for i in range(len(w)):
        l=0
        for x in z[i:i+n]:l=k*l+x
        a.append(l)
    assert len(set(a))==len(a)
    i=a.index(min(a));return tuple(a[i:]+a[:i])

def potential_cycles(k,n,files):
    seen=set();out=[]
    for f in files:
        w=json.load(open(f));w=w['word']if isinstance(w,dict)else w
        assert len(w)==k**(n-1)
        for p in itertools.permutations(range(k)):
            q=labeled_cycle([p[a]for a in w],k,n)
            if q in seen:continue
            seen.add(q);out.append(q)
    return out

def solve(k,n,T,cycles,budget=200000):
    V,E=graph(k,n,T);D,r=preprocess(V,E,k,n)
    if D is None:return None,r,[]
    V,E,cls,true,it,old=D;N=k**n;M=len(E)
    reps={r for r,s in cls.values()};idx={r:i+1 for i,r in enumerate(sorted(reps))}
    expr=[-idx[r]if s else idx[r]for r,s in cls.values()]
    pool=IDPool(start_from=len(idx)+1);C=[];lab=[[]for _ in range(N)];out=[{}for _ in V];inn=[[]for _ in V]
    for i,(a,b,l,c)in enumerate(E):lab[l].append(i);out[a][l]=i;inn[b].append(i)
    for i in true:C.append([expr[i]])
    for row in lab:C+=CardEnc.equals([expr[i]for i in row],1,vpool=pool,encoding=EncType.seqcounter).clauses
    for a,b in zip(inn,out):
        A=Counter(expr[i]for i in a);B=Counter(expr[i]for i in b.values());co=A&B;A-=co;B-=co
        aa=list(A.elements());bb=list(B.elements());ls=aa+[-j for j in bb]
        if ls:C+=CardEnc.equals(ls,len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    options=[]
    for labels in cycles:
        emb=[]
        for i in lab[labels[0]]:
            a,b,l,c=E[i];v=b;ids=[i]
            for l in labels[1:]:
                if l not in out[v]:break
                j=out[v][l];ids.append(j);v=E[j][1]
            if len(ids)==len(labels) and v==a:emb.append(ids)
        if emb:options.append((sum(1<<l for l in labels),emb))
    print('compatible prior-order cycles',len(options),'of',len(cycles),flush=True)
    # Maximum small packing of disjoint label sets. At most k-1 can coexist
    # since pure length-n runs never occur in a lower-order DB cycle.
    best=[]
    def dfs(at,used,path):
        nonlocal best
        if len(path)>len(best):best=path[:]
        if len(path)>=k-1:return True
        for i in range(at,len(options)):
            if not(options[i][0]&used):
                if dfs(i+1,used|options[i][0],path+[i]):return True
        return False
    # cap huge packing searches; typically only dozens of compatible options.
    if len(options)<=300:dfs(0,0,[])
    else:
        for i,(m,emb)in enumerate(options):
            if not any(options[j][0]&m for j in best):best.append(i)
    gates={};frozen=set()
    for i in best:
        mask,emb=options[i];gate=pool.id();gates[gate]=emb;frozen.add(gate)
        C.append([-gate]+[expr[x[0]]for x in emb])
        for x in emb:
            for j in x[1:]:C.append([-gate,-expr[x[0]],expr[j]])
    initial=len(frozen);print('locked cycles',initial,'labels',initial*k**(n-1),'vars',len(idx),'edges',M,flush=True)
    cuts=0;iters=0;caprelease=0;unsatrelease=0
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while iters<100 and S.accum_stats()['conflicts']<budget:
            iters+=1;S.conf_budget(min(20000,budget-S.accum_stats()['conflicts']))
            r=S.solve_limited(assumptions=list(frozen))
            if r is False:
                core=S.get_core()
                if not core:return None,'UNSAT',[initial,len(frozen),unsatrelease,caprelease,cuts,S.accum_stats()['conflicts']]
                g=min(core,key=lambda e:len(gates[e]));frozen.discard(g);unsatrelease+=1;continue
            if r is None:
                if frozen:g=min(frozen,key=lambda e:len(gates[e]));frozen.remove(g);caprelease+=1
                else:break
                continue
            mod=set(S.get_model());selected=[i for i,e in enumerate(expr)if e in mod];assert len(selected)==N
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
                    a,z=stack[-1]
                    if adj[a]:i=adj[a].pop();u,b,l,c=E[i];stack.append((b,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:n-1];assert len(w)==N and len({tuple(ww[i:i+n])for i in range(N)})==N
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return w,'SAT',[initial,len(frozen),unsatrelease,caprelease,cuts,S.accum_stats()['conflicts']]
            for A in parts:
                if 0 in A:continue
                internal=[];outgoing=[]
                for a in A:
                    for i in out[a].values():
                        (internal if E[i][1]in A else outgoing).append(expr[i])
                for x in set(internal):S.add_clause([-x]+list(set(outgoing)))
                cuts+=1
    return None,'CAP',[initial,len(frozen),unsatrelease,caprelease,cuts,budget]
if __name__=='__main__':
    k=5;n=4;budget=int(sys.argv[1]);files=['dbboxSAT-3-5-order.json','dbbox-3-5-anchorcyclic.json','dbdynamic-3-5.json','dbflow-symmetry-3-5.json']
    cs=potential_cycles(k,n,files);print('prior-order relabelled cycles',len(cs),flush=True);t=time.perf_counter()
    # chain, moderate single incomparability, and symmetric boxes
    cases=[]
    for g in [(1,1,1,1),(1,1,2),(1,2,1),(2,1,1),(2,2),(1,3),(3,1),(4,)]:
        m=k-1;lev=[j for j,a in enumerate(g)for _ in range(a)];T=np.zeros((m,m),dtype=np.int8)
        for a,b in itertools.permutations(range(m),2):T[a,b]=0 if lev[a]<lev[b]else n if lev[a]>lev[b]else n//2
        cases.append((str(g),T))
    for mode in ['anchorcyclic','order']:cases.append((mode,offsets(k,n,mode)))
    for name,T in cases:
        w,r,stats=solve(k,n,T,cs,budget)
        print(n,k,name,r,stats,'sec',round(time.perf_counter()-t,3),flush=True)
        if w:json.dump({'T':T.tolist(),'word':w},open('dbflow-orderlift-4-5.json','w'));break
