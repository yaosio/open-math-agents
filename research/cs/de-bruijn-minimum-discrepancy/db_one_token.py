"""One-token histogram construction for odd alphabet sizes:
forbid augmented support contained in a cyclic interval of length <=floor(k/2).
Each complementary pair has shorter interval count in [0,n], so every
prefix pair difference bounded n. Not all de Bruijn cycles admit this form."""
import itertools,random,sys,time,json
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def solve(n,k,layers,budget=100000):
    L=k**n;m=k**(n-1)
    W=list(itertools.product(range(k),repeat=n))
    masks=[sum(1<<((a+i)%k)for i in range(k//2))for a in range(k)]
    support=[sum(1<<a for a in set(s))for s in W]
    allowed=[{d for d in range(k) if not any((c|(1<<d))&~b==0 for b in masks)}for c in support]
    F=lambda s:s%m*k+(s//m+1)%k
    O=[];oid=[-1]*L
    for s in range(L):
        if oid[s]>=0:continue
        q=[];a=s
        while oid[a]<0:oid[a]=len(O);q.append(a);a=F(a)
        O.append(q)
    A=[set.intersection(*(allowed[s]for s in q))for q in O]
    bad={i for i,a in enumerate(A)if not a}
    print('one-token',n,k,'orbits',len(O),'bad',len(bad),'sizes',Counter(map(len,A)),flush=True)
    if any(not a for a in allowed):return None
    rel=[set()for q in O]
    for s in range(L):
        for b in range(k):rel[oid[s]].add(oid[b*m+s%m])
    core=set(bad)
    for _ in range(layers):core|=set.union(*(rel[i]for i in core))
    Q=sorted(s for i in core for s in O[i]);QS=set(Q)
    print('core',layers,len(core),'of',len(O),'labels',len(Q),flush=True)
    pool=IDPool();cl=[];dvar={s:{d:pool.id()for d in allowed[s]}for s in Q}
    for ds in dvar.values():cl+=CardEnc.equals(list(ds.values()),1,vpool=pool,encoding=EncType.seqcounter).clauses
    out={s:[]for s in Q};inc={s:[]for s in Q};arcs={}
    for s in Q:
        b=s//m;normal=(b+1)%k
        for c in range(k):
            t=s%m*k+c
            if t not in QS:continue
            opts=[(d,d)for d in allowed[s]&allowed[t]]if c==normal else [(c,normal)]if c in allowed[s]and normal in allowed[t]else []
            if not opts:continue
            z=pool.id();arcs[z]=(s,t);out[s].append(z);inc[t].append(z)
            cl.append([-z]+[dvar[s][d]for d,dt in opts])
            for d,dt in opts:cl.append([-z,-dvar[s][d],dvar[t][dt]])
    for x in list(out.values())+list(inc.values()):
        if not x:return None
        cl+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
    r=random.Random(5);st=time.perf_counter();best=0
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        for it in range(100):
            S.conf_budget(budget-S.accum_stats()['conflicts'])
            ok=S.solve_limited()
            if ok is not True:print('result',ok,'conflicts',S.accum_stats()['conflicts'],'sec',time.perf_counter()-st,flush=True);break
            M=set(S.get_model());pp={arcs[z][0]:arcs[z][1]for z in M if z in arcs}
            rem=set(Q);parts=[]
            while rem:
                s=min(rem);q=[s];rem.remove(s);t=pp[s]
                while t!=s:q.append(t);rem.remove(t);t=pp[t]
                parts.append(q)
            if len(parts)>1:
                for C in parts:
                    C=set(C);S.add_clause([z for s in C for z in out[s]if arcs[z][1]not in C])
                continue
            dep={s:next(d for d,z in dvar[s].items()if z in M)for s in Q}
            for tr in range(60):
                pp2=dict(pp);d=dict(dep);grown=set(core);front=list(Q)
                while True:
                    choices=[]
                    for u in front:
                        if pp2[u]!=F(u):continue
                        v=((d[u]-1)%k)*m+u%m;o=oid[v]
                        if o in grown or (u//m+1)%k not in A[o]:continue
                        choices.append((len(A[o]),r.random(),u,v,o,(u//m+1)%k))
                    if not choices:break
                    _,_,u,v,o,dnew=min(choices);grown.add(o)
                    for s in O[o]:pp2[s]=F(s);d[s]=dnew;front.append(s)
                    pp2[u],pp2[v]=pp2[v],pp2[u]
                if len(grown)>best:best=len(grown);print('attach',it,tr,'best',best,'of',len(O),flush=True)
                if len(grown)==len(O):
                    s=0;w=[]
                    for _ in range(L):w.append(s//m);s=pp2[s]
                    assert s==0 and len({tuple((w+w[:n-1])[i:i+n])for i in range(L)})==L
                    for a,b in itertools.combinations(range(k),2):
                        x=lo=hi=0
                        for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                        assert hi-lo<=n
                    json.dump({'word':w,'core':Q,'depth':dep,'core_next':pp},open(f'dbone-token-{n}-{k}.json','w'))
                    print('FOUND',n,k,time.perf_counter()-st,flush=True);return w
            S.add_clause([-z for z,(s,t)in arcs.items()if pp[s]==t])
            if time.perf_counter()-st>90:break
if __name__=='__main__':
    n,k=map(int,sys.argv[1:3])
    for layers in map(int,sys.argv[3:]):
        if solve(n,k,layers):break
