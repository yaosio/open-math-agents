"""Exact bounded repair around published near-miss, no induced-core restriction.
Delete <=k old edges and add <=k new ones; degree cap and min4.
Lazy radius-three constraints generated from actual missing pairs. Any UNSAT
is an exclusion only for this edit radius; any capped result is unknown.
"""
import json,pathlib,itertools as it,collections,time,sys
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from fixed_interface import bad_pairs

def run(n,k,limit=40000,iters=40,cuts=True):
    old=set(map(tuple,json.load(open(pathlib.Path(__file__).resolve().parent.parent/f'certificates/source-nearmiss-{n}.json'))['edges']))
    pool=IDPool();E={e:pool.id(e) for e in it.combinations(range(n),2)}
    cl=[]
    def atmost(xs,r):cl.extend(CardEnc.atmost(xs,r,vpool=pool,encoding=EncType.seqcounter).clauses)
    for u in range(n):
        xs=[E[tuple(sorted((u,v)))] for v in range(n) if u!=v]
        atmost(xs,5);cl.extend(CardEnc.atleast(xs,4,vpool=pool,encoding=EncType.seqcounter).clauses)
    atmost([-E[e] for e in old],k);atmost([x for e,x in E.items() if e not in old],k)
    if cuts:
        A=[set() for _ in range(n)]
        for a,b in old:A[a].add(b);A[b].add(a)
        free=[pool.id(('free-port',u)) for u in range(n)]
        for u in range(n):
            if len(A[u])<5:cl.append([free[u]])
            else:
                xs=[-E[tuple(sorted((u,v)))] for v in A[u]]
                cl.append([-free[u],*xs])
                cl.extend([[-x,free[u]] for x in xs])
        for (a,b),x in E.items():
            if (a,b) not in old:cl.extend([[-x,free[a]],[-x,free[b]]])
        for u,v in bad_pairs(n,old):
            N1=lambda a:{a}|A[a]
            N2=lambda a:N1(a)|set.union(*(A[w] for w in A[a]))
            for a in [u,v]:cl.append([free[x] for x in N2(a)])
            cl.append([free[x] for x in N1(u)|N1(v)])
            bridge=[E[tuple(sorted((a,b)))] for a in A[u] for b in A[v] if a!=b and tuple(sorted((a,b))) not in old]
            cl.append([free[u],free[v],*bridge])
    cache={};terms={}
    def edge(a,b):return E[tuple(sorted((a,b)))]
    def join(x,y):
        key=tuple(sorted((x,y)))
        if key not in terms:
            z=pool.id(('join',key));terms[key]=z;cl.extend([[-z,x],[-z,y]])
        return terms[key]
    def r2(a,b):
        if a==b:return True
        key=tuple(sorted((a,b)))
        if key not in cache:
            x=pool.id(('r2',key));cache[key]=x
            opts=[edge(a,b)]+[join(edge(a,c),edge(c,b)) for c in range(n) if c!=a and c!=b]
            cl.append([-x,*opts])
        return cache[key]
    targets=set()
    def demand(a,b):
        if (a,b) in targets:return
        targets.add((a,b));opts=[r2(a,b)]
        for c in range(n):
            if c!=a and c!=b:opts.append(join(edge(b,c),r2(a,c)))
        cl.append(opts)
    for a,b in bad_pairs(n,old):demand(a,b)
    t=time.monotonic()
    print('base',n,k,len(cl),len(targets),flush=True)
    with Solver(name='cadical153',bootstrap_with=cl) as s:
        s.set_phases([x if e in old else -x for e,x in E.items()])
        best=10000
        for i in range(iters):
            s.conf_budget(limit);ans=s.solve_limited()
            print(i,ans,'time',time.monotonic()-t,'clauses',len(cl),'targets',len(targets),s.accum_stats(),flush=True)
            if not ans:return ans
            vals=set(s.get_model());new={e for e,x in E.items() if x in vals}
            assert len(old-new)<=k and len(new-old)<=k
            assert max(collections.Counter(v for e in new for v in e).values())<=5
            bad=bad_pairs(n,new);assert not targets&set(bad)
            if len(bad)<best:
                best=len(bad);print('BEST',best,'edits',len(old-new),len(new-old),flush=True)
                path=f'/tmp/dd-repair-{n}-{k}-best.json'
                json.dump({'n':n,'edges':sorted(new),'bad_pairs':bad},open(path,'w'))
            if not bad:
                path=f'/tmp/degdiam-solution-{n}.txt';open(path,'w').write(f'{n} {len(new)}\n'+'\n'.join(f'{a} {b}' for a,b in sorted(new))+'\n');print('VALID',path,flush=True);return True
            # Choose orientation with already factored root whenever possible.
            # New pairs with repeated roots reduce the formula size.
            counts=collections.Counter(v for e in bad for v in e)
            selected=sorted(bad,key=lambda e:(-max(counts[v] for v in e),e))[:30]
            start=len(cl)
            for a,b in selected:demand(a,b)
            s.append_formula(cl[start:])
    print('ITERATION CAP',flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 40000)
