"""Lock disjoint cyclic-permutation blocks covering distinct triples as
balanced embedding options; leave repeated words and unlocked blocks free.
Incrementally release gates via exact UNSAT cores or bounded heuristic caps.
No UNSAT conclusion unless all locks released and proof exact."""
import itertools,time,json,sys,numpy as np
from collections import defaultdict,Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_hall import graph,classdata
from dbflow_hall_sat import preprocess

def solve(k,T,cycles,budget=100000):
    V,E=graph(k,3,T);D,r=preprocess(V,E,k,3)
    if D is None:return None,r,[]
    V,E,cls,true,it,old=D;N=k**3;M=len(E)
    reps={r for r,s in cls.values()};idx={r:i+1 for i,r in enumerate(sorted(reps))}
    expr=[-idx[r]if s else idx[r]for r,s in cls.values()]
    pool=IDPool(start_from=len(idx)+1);C=[];lab=[[]for _ in range(N)];out=[{}for _ in V];inn=[[]for _ in V]
    for i,(a,b,l,c)in enumerate(E):lab[l].append(i);out[a][l]=i;inn[b].append(i)
    for i in true:C.append([expr[i]])
    for row in lab:C+=CardEnc.equals([expr[i]for i in row],1,vpool=pool,encoding=EncType.seqcounter).clauses
    for a,b in zip(inn,out):
        A=Counter(expr[i]for i in a);B=Counter(expr[i]for i in b.values());com=A&B;A-=com;B-=com
        aa=list(A.elements());bb=list(B.elements());ls=aa+[-j for j in bb]
        if ls:C+=CardEnc.equals(ls,len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    gates={};frozen=set();embcount=0
    for w in cycles:
        w=w+w[:2];labels=[w[i]*k*k+w[i+1]*k+w[i+2]for i in range(k)];emb=[]
        for i in lab[labels[0]]:
            a,b,l,c=E[i];v=b;ids=[i]
            for l in labels[1:]:
                if l not in out[v]:break
                j=out[v][l];ids.append(j);v=E[j][1]
            if len(ids)==k and v==a:emb.append(ids)
        if not emb:continue
        gate=pool.id();gates[gate]=emb;frozen.add(gate);embcount+=len(emb)
        C.append([-gate]+[expr[x[0]]for x in emb])
        for x in emb:
            for i in x[1:]:C.append([-gate,-expr[x[0]],expr[i]])
    initial=len(frozen);print('locked',initial,'of',len(cycles),'embeddings',embcount,'vars',len(idx),'edges',M,flush=True)
    cuts=0;iters=0;caprelease=0;unsatrelease=0
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while iters<100 and S.accum_stats()['conflicts']<budget:
            iters+=1;S.conf_budget(min(10000,budget-S.accum_stats()['conflicts']))
            r=S.solve_limited(assumptions=list(frozen))
            if r is False:
                core=S.get_core()
                if not core:return None,'UNSAT',[initial,len(frozen),unsatrelease,caprelease,cuts,S.accum_stats()['conflicts']]
                # Unlock a gate in the core whose embedding domain is smallest.
                g=min(core,key=lambda e:len(gates[e]));frozen.discard(g);unsatrelease+=1
                continue
            if r is None:
                if frozen:g=min(frozen,key=lambda e:len(gates[e]));frozen.discard(g);caprelease+=1
                else:break
                continue
            mod=set(S.get_model());selected=[i for i,e in enumerate(expr)if e in mod]
            assert len(selected)==N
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
                w=word[::-1];ww=w+w[:2];assert len(w)==N and len({tuple(ww[i:i+3])for i in range(N)})==N
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=3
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
    k=int(sys.argv[1]);limit=int(sys.argv[2]);budget=int(sys.argv[3]);n=3
    cycles=json.load(open(f'distinct-triple-group-{k}.json'))['cycles']
    R=json.load(open(f'dbflow-box-rank-{k}.json'));st=time.perf_counter()
    for cnt,c,orb in R[:limit]:
        T=classdata(k,n,c);w,r,stats=solve(k,T,cycles,budget)
        print(c,cnt,r,stats,'seconds',round(time.perf_counter()-st,3),flush=True)
        if w:json.dump({'T':T.tolist(),'word':w},open(f'dbflow-perm-locked-{k}.json','w'));break
