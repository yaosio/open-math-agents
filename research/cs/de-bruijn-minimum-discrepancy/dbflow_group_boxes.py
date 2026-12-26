"""Metric boxes invariant under an alphabet permutation fixing 0.
Enumerate pair-offset orbits (with reverse constraints) instead of independent
pair choices. For small fixed cases search all triangle-compatible choices;
for larger groups use ordered cyclic/independent level templates."""
import itertools,json,time,sys,numpy as np
from dbflow_symmetry import solve as sym_solve

def valid(T,n):
    m=len(T)
    return all(T[a,b]+T[b,c]>=T[a,c]for a,b,c in itertools.permutations(range(m),3))

def pair_orbits(g,n):
    k=len(g);rem=set(itertools.permutations(range(1,k),2));rows=[]
    while rem:
        p=min(rem);a,b=p;q=[]
        while (a,b)not in q:q.append((a,b));a,b=g[a],g[b]
        r={(b,a)for a,b in q};same=bool(r&set(q))
        if same and n%2:return None
        rem-=set(q)|r;rows.append((q,list(r),same))
    return rows
def all_boxes(k,n,g):
    rows=pair_orbits(g,n)
    if rows is None:return
    for vals in itertools.product(*([n//2]if same else range(n+1)for _,_,same in rows)):
        T=np.zeros((k-1,k-1),dtype=np.int8)
        for (q,r,same),v in zip(rows,vals):
            for a,b in q:T[a-1,b-1]=v
            for a,b in r:T[a-1,b-1]=n-v
        if valid(T,n):yield vals,T
def level_box(groups,n):
    k=1+sum(groups);T=np.zeros((k-1,k-1),dtype=np.int8);g=[0];start=1
    levels=[];local=[]
    for j,m in enumerate(groups):
        g.extend(start+(i+1)%m for i in range(m));start+=m
        levels.extend([j]*m);local.extend(range(m))
    for a,b in itertools.permutations(range(k-1),2):
        if levels[a]<levels[b]:T[a,b]=0
        elif levels[a]>levels[b]:T[a,b]=n
        else:
            m=groups[levels[a]];d=(local[b]-local[a])%m
            if m%2:T[a,b]=n//2 if d<=m//2 else n-n//2
            else:T[a,b]=n//2
    assert valid(T,n)
    return T,g

def rank(T,n):
    k=len(T)+1;X=np.array(list(itertools.product(range(n+1),repeat=k-1)),dtype=np.int8)
    good=np.ones(len(X),dtype=bool)
    for a,b in itertools.combinations(range(k-1),2):
        d=X[:,a]-X[:,b];good&=(d>=-T[a,b])&(d<=n-T[a,b])
    return int(good.sum())
if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);mode=sys.argv[4];t=time.perf_counter()
    cases=[]
    if mode=='double':
        g=[0,2,1,4,3]
        assert k==5
        cases=[(str(vals),T,g)for vals,T in all_boxes(k,n,g)]
    elif mode=='cycle':
        g=[0,2,3,4,1]
        assert k==5
        cases=[(str(vals),T,g)for vals,T in all_boxes(k,n,g)]
    else:
        # all placements of two cyclic triples and singleton groups
        ss=[3,3]+[1]*(k-7)
        groups=sorted(set(itertools.permutations(ss)))
        for gr in groups:
            T,g=level_box(gr,n);cases.append((str(gr),T,g))
        # additional cyclic block patterns with one larger odd cycle
        for size in range(5,k,2):
            for gr in sorted(set(itertools.permutations([size]+[1]*(k-1-size)))):
                T,g=level_box(gr,n);cases.append((str(gr),T,g))
    print('cases',len(cases),flush=True)
    for name,T,g in sorted(cases,key=lambda x:rank(x[1],n)):
        w,r,stats=sym_solve(k,n,T,g,budget)
        print(n,k,name,r,stats,'time',round(time.perf_counter()-t,3),flush=True)
        if w:json.dump({'T':T.tolist(),'g':g,'word':w},open(f'dbflow-groupbox-{n}-{k}-{mode}.json','w'));break
        if time.perf_counter()-t>200:break
