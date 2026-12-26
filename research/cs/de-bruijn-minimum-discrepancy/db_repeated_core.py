"""Exact SAT for the subcycle containing every ordered triple with repeats,
no distinct triple. If solvable, try filling remaining distinct triples with
cyclic permutation cycles in the same potential box. Restricted strategy."""
import sys,json,itertools,time,numpy as np
from collections import defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from dbbox_general import graph
from dbflow_hall import classdata

def repeat(l,k):
    a=l//(k*k);b=(l//k)%k;c=l%k
    return a==b or b==c or a==c
def restrict(V,E,k):
    E=[e for e in E if repeat(e[2],k)]
    inn=[[]for v in V];out=[[]for v in V]
    for i,(a,b,l,z)in enumerate(E):out[a].append(b);inn[b].append(a)
    def reach(g):
        q=[0];s={0}
        for a in q:
            for b in g[a]:
                if b not in s:s.add(b);q.append(b)
        return s
    both=reach(inn)&reach(out);ids={a:i for i,a in enumerate(sorted(both))}
    return [V[a]for a in sorted(both)],[(ids[a],ids[b],l,z)for a,b,l,z in E if a in both and b in both]

def solve(V,E,k,budget=30000):
    V,E=restrict(V,E,k)
    L=[l for l in range(k**3)if repeat(l,k)];lab={l:[]for l in L};M=len(E)
    pool=IDPool(start_from=M+1);C=[]
    inc=[[]for _ in V];out=[[]for _ in V]
    for i,(a,b,l,z)in enumerate(E,1):inc[b].append(i);out[a].append(i);lab[l].append(i)
    if any(not v for v in lab.values()):return None,'missing',[len(V),M,len([l for l,v in lab.items()if not v])]
    for v in lab.values():C+=CardEnc.equals(v,1,vpool=pool,encoding=EncType.seqcounter).clauses
    for a,b in zip(inc,out):
        if a or b:C+=CardEnc.equals(a+[-j for j in b],len(b),vpool=pool,encoding=EncType.seqcounter).clauses
    cuts=0
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);r=S.solve_limited()
            if r is not True:return None,'UNSAT'if r is False else 'CAP',[len(V),M,cuts,S.accum_stats()['conflicts']]
            model=set(S.get_model());chosen=[i for i in range(1,M+1)if i in model]
            adj=defaultdict(list);und=defaultdict(set)
            for i in chosen:
                a,b,l,z=E[i-1];adj[a].append(i);und[a].add(b);und[b].add(a)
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
                    if adj[a]:
                        i=adj[a].pop();u,b,l,c=E[i-1];stack.append((b,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:2];assert len(w)==len(L) and sorted(ww[i]*k*k+ww[i+1]*k+ww[i+2]for i in range(len(w)))==L
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=3
                return (w,[V[a]for a in und]),'SAT',[len(V),M,cuts,S.accum_stats()['conflicts']]
            for C in parts:
                if 0 in C:continue
                internal=[];outgoing=[]
                for a in C:
                    for i in out[a]:
                        (internal if E[i-1][1]in C else outgoing).append(i)
                for i in internal:S.add_clause([-i]+outgoing)
                cuts+=1
    return None,'CAP',[len(V),M,cuts,budget]

if __name__=='__main__':
    k=int(sys.argv[1]);limit=int(sys.argv[2]);budget=int(sys.argv[3])
    R=json.load(open(f'dbflow-box-rank-{k}.json'));t=time.perf_counter()
    for cnt,c,orb in R[:limit]:
        T=classdata(k,3,c);V,E=graph(k,3,T)
        w,r,stats=solve(V,E,k,budget)
        print(c,cnt,r,stats,'sec',round(time.perf_counter()-t,3),flush=True)
        if w:
            json.dump({'T':T.tolist(),'word':w[0],'vertices':w[1],'class':c},open(f'db-repeated-core-{k}-{c}.json','w'))
