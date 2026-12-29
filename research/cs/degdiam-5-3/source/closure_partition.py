"""Necessary bin selection constraints for arbitrary induced near-miss subcores.
SAT of this relaxation is NOT a graph witness. Exact fixed-interface checks
can be run on each selected cover; capped enumeration is not an exclusion.
"""
import itertools as it,collections,time,sys
from core_closure import core_data,enumerate_bins
from fixed_interface import bad_pairs,model
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType

def build(n,dropped):
    data,bad=core_data(dropped)
    if data is None:return None,None,[[]],None
    C,A,S,P,cap,D,N=data;good,_,_=enumerate_bins(dropped)
    ci=dict(zip(P,cap));di=dict(zip(P,D));ni=dict(zip(P,N))
    B=[frozenset(g) for g in good for _ in range(min(ci[p] for p in g))]
    if len(B)>4500:return None,None,None,None
    K=n-len(C);pool=IDPool();xs=[pool.id(('bin',i)) for i in range(len(B))]
    cl=[];uses=collections.defaultdict(list);cover=collections.defaultdict(list)
    for i,b in enumerate(B):
        cov=0
        for p in b:cov|=ni[p]
        for p in b:
            uses[p].append(xs[i])
            for s in range(len(S)):
                if cov>>s&1:cover[p,s].append(xs[i])
        if i and b==B[i-1]:cl.append([-xs[i],xs[i-1]])
    for p in P:
        cl+=CardEnc.atmost(uses[p],ci[p],vpool=pool,encoding=EncType.seqcounter).clauses
        for s in range(len(S)):
            if di[p]>>s&1:cl.append(cover[p,s])
    cl+=CardEnc.atmost(xs,K,vpool=pool,encoding=EncType.seqcounter).clauses
    # Minimum degree 4: a degree-3 root reaches at most 1+3+12+48=64.
    for p in P:
        lo=ci[p]-1
        if lo>0:cl+=CardEnc.atleast(uses[p],lo,vpool=pool,encoding=EncType.seqcounter).clauses
    # Saturated roots: count all core vertices already within 3,
    # then each bin touched at core distance <=2, plus remaining
    # neighbors of bins touched at distance <=1. Overcounting is safe.
    for v in S:
        R1=A[v];R2=R1|set.union(*(A[w] for w in R1))|{v}
        R3=R2|set.union(*(A[w] for w in R2))
        terms=[]
        for b,x in zip(B,xs):
            wt=int(bool(b&R2))
            if b&R1:wt+=len(b-R3)+5-len(b)
            terms.extend([x]*wt)
        need=n-len(R3)
        if len(terms)<need:cl.append([])
        elif need>0:cl+=CardEnc.atleast(terms,need,vpool=pool,encoding=EncType.seqcounter).clauses
    # Fast bit masks for the no-shortcut condition for each bin.
    units={p for p in P if ci[p]==1};masks=[sum(1<<p for p in b) for b in B]
    um=[sum(1<<p for p in b&units) for b in B]
    nb=[sum(1<<p for p in set.union(*(A[q] for q in b))) for b in B]
    far={}
    for p in units:
        seen={p}
        for _ in range(3):seen|=set.union(*(A[q] for q in seen))
        far[p]=sum(1<<q for q in units-seen)
    forced=[[] for _ in B];excluded=0;fcount=0
    t=time.monotonic()
    for i,b in enumerate(B):
      for j in range(i):
        if um[i]&um[j]:continue # already incompatible
        c=B[j]
        left=um[i]&~nb[j];right=um[j]&~nb[i]
        need=False
        while left:
            a=left&-left;left-=a
            if far[a.bit_length()-1]&right:need=True;break
        if need:
            fcount+=1
            if len(b)==5 or len(c)==5:
                cl.append([-xs[i],-xs[j]]);excluded+=1
            else:forced[i].append(xs[j]);forced[j].append(xs[i])
        elif len(b)==len(c)==5 and not (masks[i]&(masks[j]|nb[j])):
            cl.append([-xs[i],-xs[j]]);excluded+=1
    for i,b in enumerate(B):
        if len(forced[i])>5-len(b):
            cl.extend([[-xs[i]]+c for c in CardEnc.atmost(forced[i],5-len(b),vpool=pool,encoding=EncType.seqcounter).clauses])
    # Any selected full bin with all unit-cap ports rules out pure hubs,
    # so when such a bin exists every outer vertex must have a nonempty bin.
    fullunit=[xs[i] for i,b in enumerate(B) if len(b)==5 and b<=units]
    if fullunit:
        allbins=pool.id('no pure hubs')
        cl.extend([[-x,allbins] for x in fullunit])
        cl.extend([[-allbins]+c for c in CardEnc.atleast(xs,K,vpool=pool,encoding=EncType.seqcounter).clauses])
    print('drop',dropped,'bins',len(B),'forced pairs',fcount,'excluded',excluded,'clauses',len(cl),'build',time.monotonic()-t,flush=True)
    return B,xs,cl,data

def run(n,dropped,limit=10):
    B,xs,cl,data=build(n,dropped)
    if cl is None:print('too many bins',dropped,flush=True);return
    if B is None:print('saturated pair obstruction',dropped,flush=True);return
    C,A,*_=data;pos={v:i for i,v in enumerate(C)};K=len(C)
    count=0;t=time.monotonic()
    with Solver(name='cadical153',bootstrap_with=cl) as sat:
      while count<limit:
        ans=sat.solve()
        if not ans:print('exhausted',count,'seconds',time.monotonic()-t,flush=True);return
        vals=set(sat.get_model());ids=[i for i,x in enumerate(xs) if x in vals];count+=1
        chosen=[B[i] for i in ids]
        print('partition',count,'sizes',dict(collections.Counter(map(len,chosen))),flush=True)
        sat.add_clause([-x if x in vals else x for x in xs])
        E=[(pos[v],pos[w]) for v in C for w in A[v] if v<w]
        E.extend((pos[v],K+j) for j,b in enumerate(chosen) for v in b)
        base,es,c=model(n,E,K)
        with Solver(name='cadical153',bootstrap_with=c) as exact:
          ans=exact.solve()
          if ans:
            vs=set(exact.get_model());new=base|{e for e,x in es.items() if x in vs}
            assert not bad_pairs(n,new)
            assert max(collections.Counter(v for e in new for v in e).values())<=5
            path=f'/tmp/degdiam-solution-{n}.txt'
            open(path,'w').write(f'{n} {len(new)}\n'+'\n'.join(f'{v} {w}' for v,w in sorted(new))+'\n')
            print('VALID',path,flush=True);return
        print('partition fail exact',count,'elapsed',time.monotonic()-t,flush=True)
    print('CAP',count,'seconds',time.monotonic()-t,flush=True)
if __name__=='__main__':
    run(int(sys.argv[1]),tuple(map(int,sys.argv[3:])),int(sys.argv[2]))
