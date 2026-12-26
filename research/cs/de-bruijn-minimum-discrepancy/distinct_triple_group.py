"""Exact cover by orbits of cyclic permutations under one alphabet
permutation. Quotient triple labels by that group, require no overlaps within
a selected cycle orbit. Trying each cycle type is exact only within that
respective symmetry restriction, not all cyclic covers."""
import itertools,json,math,time,sys
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def partitions(k,lo=1):
    if not k:yield []
    for n in range(lo,k+1):
        for x in partitions(k-n,n):yield [n]+x
def perm_from_type(t):
    p=[];s=0
    for n in t:
        p.extend(s+(i+1)%n for i in range(n));s+=n
    return p
def canon(p):
    i=p.index(0);return p[i:]+p[:i]
def solve(k,t,budget=20000):
    g=perm_from_type(t);L=list(itertools.permutations(range(k),3));oid={}
    for v in L:
        if v in oid:continue
        w=v;z=[]
        while w not in z:z.append(w);w=tuple(g[a]for a in w)
        r=min(z)
        for w in z:oid[w]=r
    reps={w:i for i,w in enumerate(sorted(set(oid.values())))}
    orbitid={w:reps[r]for w,r in oid.items()};seen=set();rows={}
    for s in itertools.permutations(range(1,k)):
        p=(0,)+s
        if p in seen:continue
        cyc=[];q=p
        while q not in seen:seen.add(q);cyc.append(q);q=canon(tuple(g[a]for a in q))
        labs=[]
        for q in cyc:
            z=q+q[:2];labs.extend(z[i:i+3] for i in range(k))
        if len(labs)!=len(set(labs)):continue
        m=sum(1<<j for j in {orbitid[w]for w in labs});rows.setdefault(m,cyc)
    M=dict(enumerate(rows,1));lab=[[]for _ in reps]
    for i,m in M.items():
        for j in range(len(lab)):
            if m>>j&1:lab[j].append(i)
    if any(not v for v in lab):return 'missing',None,len(reps),len(rows),0
    pool=IDPool(start_from=len(rows)+1);C=[]
    for x in lab:C+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    with Solver(name='cadical195',bootstrap_with=C)as S:
        S.conf_budget(budget);r=S.solve_limited()
        if r is not True:return 'UNSAT'if r is False else 'CAP',None,len(reps),len(rows),S.accum_stats()['conflicts']
        model=set(S.get_model());q=[p for i,m in M.items()if i in model for p in rows[m]]
        labels=[]
        for z in q:
            z=z+z[:2];labels.extend(z[i:i+3]for i in range(k))
        assert sorted(labels)==L
        return 'SAT',q,len(reps),len(rows),S.accum_stats()['conflicts']
if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        ts=[t for t in partitions(k)if math.lcm(*t)>1]
        ts.sort(key=lambda t:-math.lcm(*t))
        for t in ts:
            st=time.perf_counter();r,w,L,C,c=solve(k,t)
            print(k,t,r,'label orbits',L,'cycle orbits',C,'conflicts',c,'sec',round(time.perf_counter()-st,4),flush=True)
            if w:
                json.dump({'type':t,'cycles':w},open(f'distinct-triple-group-{k}.json','w'));break
