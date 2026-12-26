"""Translation-equivariant decomposition of ordered distinct triples into
cyclic permutation blocks, for prime k. Quotient triples by additive
translation to adjacent nonzero difference pairs. Non-affine translation orbit
has k cycles; require its k difference pairs distinct. Affine cycles contribute
one pair each. Exact cover tiny difference universe; expand and check all triples."""
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
import itertools,time,sys,json

def solve(k):
    L=[(a,b)for a,b in itertools.product(range(1,k),repeat=2)if (a+b)%k]
    idx={v:i for i,v in enumerate(L)};rows={}
    for tail in itertools.permutations(range(1,k)):
        p=(0,)+tail;d=tuple((p[(i+1)%k]-p[i])%k for i in range(k))
        if d!=min(d[i:]+d[:i]for i in range(k)):continue
        pairs={(d[i],d[(i+1)%k])for i in range(k)}
        if len(pairs)==1 or len(pairs)==k:
            m=sum(1<<idx[v]for v in pairs);rows.setdefault(m,(p,d))
    masks=list(rows);lab=[[]for _ in L]
    for i,m in enumerate(masks,1):
        for j in range(len(L)):
            if m>>j&1:lab[j].append(i)
    if any(not x for x in lab):return 'missing',None,len(rows),0
    pool=IDPool(start_from=len(rows)+1);C=[]
    for x in lab:C+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    with Solver(name='cadical195',bootstrap_with=C)as S:
        S.conf_budget(50000);r=S.solve_limited()
        if r is not True:return 'UNSAT'if r is False else 'CAP',None,len(rows),S.accum_stats()['conflicts']
        mod=set(S.get_model());q=[];seeds=[]
        for i,m in enumerate(masks,1):
            if i not in mod:continue
            p,d=rows[m];seeds.append(list(p))
            for t in range(1 if m.bit_count()==1 else k):
                x=tuple((a+t)%k for a in p)
                # canonical rotation starting at 0
                j=x.index(0);q.append(x[j:]+x[:j])
        labels=[]
        for p in q:
            p=p+p[:2];labels.extend(p[i:i+3]for i in range(k))
        assert sorted(labels)==list(itertools.permutations(range(k),3))
        return 'SAT',{'seeds':seeds,'cycles':q},len(rows),S.accum_stats()['conflicts']
if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        t=time.perf_counter();r,w,m,z=solve(k);print(k,r,'difference types', (k-1)*(k-2),'rows',m,'conflicts',z,'sec',round(time.perf_counter()-t,4),flush=True)
        if w:json.dump(w,open(f'distinct-triple-translation-{k}.json','w'))
