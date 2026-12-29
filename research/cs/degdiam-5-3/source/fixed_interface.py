"""Exact SAT for fixed induced core and fixed core-to-outer incidence.
All outer edges can change; degree <=5 and every pair at distance <=3.
Encode only pairs not already connected within 3 in the fixed graph.
Every possible short path gives a conjunction of <=3 outer edges.
Minimize each DNF by subsumption, and share conjunction literals.
This is a restriction, not a global upper bound.
"""
import itertools as it, json, pathlib,time
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def bad_pairs(n,E):
    A=[set() for _ in range(n)]
    for a,b in E:A[a].add(b);A[b].add(a)
    bad=[]
    for a in range(n):
        seen=fr={a}
        for _ in range(3):
            fr=set.union(*(A[x] for x in fr))-seen if fr else set()
            seen|=fr
        bad += [(a,b) for b in range(a+1,n) if b not in seen]
    return bad

def model(n,old,K=60):
    C={(a,b) for a,b in old if a<K};outer=list(range(K,n))
    A=[set() for _ in range(n)]
    for a,b in C:A[a].add(b);A[b].add(a)
    B=[s.copy() for s in A]
    for a,b in it.combinations(outer,2):B[a].add(b);B[b].add(a)
    pool=IDPool();es={e:pool.id(e) for e in it.combinations(outer,2)}
    clauses=[];hist=Counter();terms_lit={};must=set()
    def AND(t):
        if len(t)==1:return es[next(iter(t))]
        if t not in terms_lit:
            x=pool.id(('path',t));terms_lit[t]=x
            clauses.extend([-x,es[e]] for e in t)
        return terms_lit[t]
    def term(path):
        return frozenset(tuple(sorted((a,b))) for a,b in zip(path,path[1:]) if min(a,b)>=K)
    candidates=bad_pairs(n,C)
    t0=time.monotonic()
    for u,v in candidates:
        ts=set()
        if v in B[u]:ts.add(term((u,v)))
        for a in B[u]&B[v]:ts.add(term((u,a,v)))
        for a in B[u]:
            if a==v:continue
            for b in B[a]&B[v]:
                if b==u:continue
                ts.add(term((u,a,b,v)))
        # Remove redundant terms, beginning with smallest.
        keep=[]
        for t in sorted(ts,key=lambda x:(len(x),sorted(x))):
            if not any(r<=t for r in keep):keep.append(t)
        assert not any(not r for r in keep)
        hist[len(keep)]+=1
        if len(keep)==1 and len(keep[0])==1:must|=keep[0]
        clauses.append([AND(t) for t in keep])
    for u in outer:
        xs=[es[tuple(sorted((u,v)))] for v in outer if u!=v]
        cap=5-len(A[u]);assert cap>=0
        clauses+=CardEnc.atmost(xs,cap,vpool=pool,encoding=EncType.seqcounter).clauses
    print('n',n,'core',K,'outer vars',len(es),'missing base pairs',len(candidates),'forced outer',len(must),
          'term vars',len(terms_lit),'clauses',len(clauses),'build seconds',time.monotonic()-t0,'DNF size histogram',hist,flush=True)
    return C,es,clauses

def run(n,K=60):
    j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/f'certificates/source-nearmiss-{n}.json'))
    old=list(map(tuple,j['edges']));C,E,cl=model(n,old,K)
    t=time.monotonic()
    with Solver(name='cadical153',bootstrap_with=cl) as sat:
        ans=sat.solve()
        print(n,ans,'seconds',time.monotonic()-t,sat.accum_stats(),flush=True)
        if ans:
            vals=set(sat.get_model());new=C|{e for e,x in E.items() if x in vals}
            assert not bad_pairs(n,new)
            assert max(Counter(x for e in new for x in e).values())<=5
            p=f'/tmp/degdiam-solution-{n}.txt';open(p,'w').write(f'{n} {len(new)}\n'+'\n'.join(f'{a} {b}' for a,b in sorted(new))+'\n')
            print('VALID',p,flush=True)
    return ans
if __name__=='__main__':
    for n in [77,78]:run(n)
