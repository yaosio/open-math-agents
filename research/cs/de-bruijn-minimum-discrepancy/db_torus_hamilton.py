"""Sufficient construction: Hamiltonian cycle of directed k^n lane-phase torus.
Each lane advances cyclically in its own permutation; exact word-window coverage
by one path variable per torus starting vertex. This imposes extra Hamiltonicity,
so UNSAT excludes only the indicated restricted (lane permutations, Hamiltonian) class.
"""
import sys,itertools,json,time,random
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def run(k,n,P,budget=30000):
    N=k**n
    phase=list(itertools.product(range(k),repeat=n))
    def ix(q):
        z=0
        for a in q:z=k*z+a
        return z
    def nex(q,j):
        qq=list(q);qq[j]=(qq[j]+1)%k
        return ix(qq)
    to=[[nex(q,j) for j in range(n)] for q in phase]
    out=[[P[j][q[j]] for j in range(n)] for q in phase]
    pool=IDPool();cla=[];edges=[[pool.id(('e',v,j)) for j in range(n)] for v in range(N)]
    labels=[[] for _ in range(N)]; starts=[[] for _ in range(N)]
    incoming=[[] for v in range(N)]
    for v in range(N):
        for j in range(n):incoming[to[v][j]].append(edges[v][j])
    for x in edges+incoming:cla+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    # For each length-n path in lane-phase graph select iff all of its edges selected.
    # Exactly one path from each vertex follows its unique successor.
    for v in range(N):
        for js in itertools.product(range(n),repeat=n):
            q=v; lab=0;a=[]
            for j in js:
                a.append(edges[q][j]);lab=lab*k+out[q][j];q=to[q][j]
            t=pool.id(('p',v,js));labels[lab].append(t);starts[v].append(t)
            for b in a:cla.append([-t,b])
            cla.append([t]+[-b for b in a])
    for x in labels:
        if not x:return 'missing',None,0,0
        cla+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    for x in starts:cla+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    cuts=0;st=time.perf_counter()
    with Solver(name='cadical195',bootstrap_with=cla) as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts'])
            ok=S.solve_limited()
            if ok is not True:return ('UNSAT' if ok is False else 'CAP'),None,cuts,S.accum_stats()['conflicts']
            model=set(S.get_model());moves=[next(j for j in range(n) if edges[v][j] in model)for v in range(N)]
            rem=set(range(N));cs=[]
            while rem:
                q=min(rem);p=[];v=q
                while v in rem:rem.remove(v);p.append(v);v=to[v][moves[v]]
                assert v==q;cs.append(p)
            if len(cs)==1:
                w=[out[v][moves[v]] for v in cs[0]]
                e=w+w[:n-1];assert len(set(tuple(e[i:i+n])for i in range(N)))==N
                # independent exact width check
                for a,b in itertools.combinations(range(k),2):
                    s=lo=hi=0
                    for c in w:s+=(c==a)-(c==b);lo=min(lo,s);hi=max(hi,s)
                    assert s==0 and hi-lo<=n
                return 'SAT',w,cuts,S.accum_stats()['conflicts']
            for c in cs:
                S.add_clause([-edges[v][moves[v]] for v in c]);cuts+=1
    return 'CAP',None,cuts,S.accum_stats()['conflicts']

if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);tries=int(sys.argv[3]) if len(sys.argv)>3 else 5
    budget=int(sys.argv[4])if len(sys.argv)>4 else 30000
    rng=random.Random(239049);base=list(range(k));rev=[0]+list(range(k-1,0,-1));zig=[0]+list(range(1,k,2))+list(range(2,k,2))
    for t in range(tries):
        if t==0:P=[base]*n
        elif t==1:P=[base]*(n-1)+[rev]
        elif t==2:P=[base]*(n-2)+[rev,zig]
        else:P=[base]+[[0]+rng.sample(list(range(1,k)),k-1)for _ in range(n-1)]
        st=time.perf_counter();r,w,cut,c=run(k,n,P,budget)
        print(n,k,t,r,c,'cuts',cut,'seconds',round(time.perf_counter()-st,3),P,flush=True)
        if w:
            json.dump({'n':n,'k':k,'P':P,'word':w},open(f'db-torus-{n}-{k}.json','w'));break
