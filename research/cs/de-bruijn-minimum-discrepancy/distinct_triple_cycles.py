"""Exact cover ordered distinct triples by cyclic permutations (rotations fixed).
This is a restricted constructive subtask, not the full DB problem."""
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
import sys,itertools,time,json
def solve(k,budget):
    p=list(itertools.permutations(range(1,k)));L=list(itertools.permutations(range(k),3));lab={w:[]for w in L}
    for i,s in enumerate(p,1):
        x=(0,)+s;x=x+x[:2]
        for j in range(k):lab[x[j:j+3]].append(i)
    pool=IDPool(start_from=len(p)+1);C=[]
    for v in lab.values():C+=CardEnc.equals(v,1,vpool=pool,encoding=EncType.seqcounter).clauses
    with Solver(name='cadical195',bootstrap_with=C)as S:
        S.conf_budget(budget);r=S.solve_limited()
        if r is True:
            model=set(S.get_model());q=[(0,)+x for i,x in enumerate(p,1)if i in model]
            assert len(q)==(k-1)*(k-2)
            allx=[]
            for x in q:
                x=x+x[:2];allx.extend(x[j:j+3]for j in range(k))
            assert sorted(allx)==L
            return 'SAT',q,len(p),len(C),S.accum_stats()['conflicts']
        return ('UNSAT'if r is False else 'CAP'),None,len(p),len(C),S.accum_stats()['conflicts']
if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        t=time.perf_counter();r,w,p,c,z=solve(k,50000);print(k,r,p,c,z,round(time.perf_counter()-t,3),flush=True)
        if w:json.dump(w,open(f'distinct-triple-cycles-{k}.json','w'))
