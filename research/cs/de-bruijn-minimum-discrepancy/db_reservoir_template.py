"""Core-only reservoir SAT plus exact discrepancy-preserving attachments.
For any word s of length n, use histogram(s)+buffer z of total n+r.
All cyclic interval counts in prescribed width-n intervals. Shift/append c
changes z by +one(next(head))-one(c). Default ICR keeps z constant.
A successor swap at equal tails is safe when the two buffer vectors differ
by exactly this transfer. Does not require alphabet symmetry of chosen arcs."""
import sys,time,itertools,json,random,heapq,numpy as np
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from db_reservoir_domains import domains

def solve(n,k,r,lo,layers,budget=60000):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1)
    F=lambda s:s%m*k+(s//m+1)%k
    bad={i for i,d in enumerate(D)if not d};rel=[set()for q in O]
    if not bad:bad={oid[0]}
    for s in range(L):
        for a in range(k):rel[oid[s]].add(oid[a*m+s%m])
    def span(s):
        w=W[s];D=[(int(w[-1])-int(w[0])-1)%k]+[(int(a)-int(b))%k for a,b in zip(w,w[1:])]
        nz=[i for i,x in enumerate(D)if x]
        if not nz:return 0
        return n-max((b-a-1)%n for a,b in zip(nz,nz[1:]+nz[:1]))
    core={i for i,q in enumerate(O)if span(q[0])<=layers}|bad
    print('short-span limit',layers,'span distribution',Counter(span(q[0])for q in O),flush=True)
    Q=sorted(s for i in core for s in O[i]);QS=set(Q)
    print('reservoir core',n,k,r,lo,'bad',len(bad),'core',len(core),'of',len(O),'states',len(Q),flush=True)
    B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};D=[set(x)for x in D]
    shift={}
    for i,z in enumerate(B):
        for a in range(k):
            for c in range(k):
                t=list(z);t[a]+=1;t[c]-=1
                if t[c]>=0:shift[i,a,c]=ix[tuple(t)]
    # The next n emitted heads are already the word s.  H_I evolves by
    # +1 for the predecessor of the interval start, -1 at its end,
    # independent of newly appended symbols. Every intermediate prefix
    # must stay in bounds. This pins the pure-run buffer uniquely.
    valid={};before=0;after=0
    dmin=[];dmax=[]
    for inds in I:
        pre=(inds[0]-1)%k;end=inds[-1]
        delta=(W==pre).astype(np.int8)-(W==end).astype(np.int8)
        pref=np.cumsum(delta,axis=1)
        dmin.append(np.minimum(0,pref.min(axis=1)))
        dmax.append(np.maximum(0,pref.max(axis=1)))
    dmin=np.array(dmin).T;dmax=np.array(dmax).T
    for s in Q:
        a=lower-IH[s];b=lower+n-IH[s]
        old=np.all((IB>=a)&(IB<=b),axis=1)
        ok=np.all((IB>=a-dmin[s])&(IB<=b-dmax[s]),axis=1)
        before+=int(old.sum());after+=int(ok.sum())
        valid[s]=np.flatnonzero(ok).tolist()
        if not valid[s]:return None
    print('buffer placements',before,'->',after,'reduction',round(before/max(1,after),3),'pure',len(valid[0]),flush=True)
    pool=IDPool();cl=[];dvar={s:{d:pool.id()for d in valid[s]}for s in Q}
    for ds in dvar.values():cl+=CardEnc.equals(list(ds.values()),1,vpool=pool,encoding=EncType.seqcounter).clauses
    out={s:[]for s in Q};inc={s:[]for s in Q};arcs={};change=[]
    for s in Q:
        a=(s//m+1)%k
        for c in range(k):
            t=s%m*k+c
            if t not in QS:continue
            opts=[(d,shift[d,a,c])for d in valid[s]if (d,a,c)in shift and shift[d,a,c]in dvar[t]]
            if not opts:continue
            z=pool.id();arcs[z]=(s,t);out[s].append(z);inc[t].append(z)
            if c!=a:change.append(z)
            cl.append([-z]+[dvar[s][d]for d,dt in opts])
            for d,dt in opts:cl.append([-z,-dvar[s][d],dvar[t][dt]])
    for row in list(out.values())+list(inc.values()):
        if not row:return None
        cl+=CardEnc.equals(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
    print('cnf',pool.top,len(cl),'nondefault',len(change),flush=True)
    st=time.perf_counter();rng=random.Random(17);best=0
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        for it in range(200):
            left=budget-S.accum_stats()['conflicts']
            if left<=0:break
            S.conf_budget(left);ok=S.solve_limited()
            if ok is not True:print('result',ok,'conflicts',S.accum_stats()['conflicts'],'sec',time.perf_counter()-st,flush=True);break
            model=set(S.get_model());pp={arcs[z][0]:arcs[z][1]for z in model if z in arcs}
            rem=set(Q);parts=[]
            while rem:
                s=min(rem);q=[s];rem.remove(s);t=pp[s]
                while t!=s:q.append(t);rem.remove(t);t=pp[t]
                parts.append(q)
            if len(parts)>1:
                for C in parts:
                    C=set(C);S.add_clause([z for s in C for z in out[s]if arcs[z][1]not in C])
                continue
            dep={s:next(d for d,z in dvar[s].items()if z in model)for s in Q}
            for tr in range(100):
                pp2=dict(pp);d=dict(dep);grown=set(core);heap=[]
                def push(u):
                    if pp2[u]!=F(u):return
                    a=(u//m+1)%k
                    for b in range(k):
                        if b==a:continue
                        v=((b-1)%k)*m+u%m;o=oid[v]
                        if o in grown:continue
                        dn=shift.get((d[u],a,b))
                        if dn in D[o]:heapq.heappush(heap,(len(D[o]),rng.random(),u,v,o,dn))
                for u in Q:push(u)
                while heap:
                    _,_,u,v,o,dn=heapq.heappop(heap)
                    if o in grown or pp2[u]!=F(u):continue
                    grown.add(o)
                    for s in O[o]:pp2[s]=F(s);d[s]=dn
                    pp2[u],pp2[v]=pp2[v],pp2[u]
                    for s in O[o]:push(s)
                if len(grown)>best:best=len(grown);print('attach',it,tr,'best',best,'of',len(O),flush=True)
                if len(grown)==len(O):
                    s=0;w=[];ss=set()
                    for _ in range(L):assert s not in ss;ss.add(s);w.append(s//m);s=pp2[s]
                    assert s==0 and len({tuple((w+w[:n-1])[i:i+n])for i in range(L)})==L
                    for a,b in itertools.combinations(range(k),2):
                        x=l=h=0
                        for c in w:x+=(c==a)-(c==b);l=min(l,x);h=max(h,x)
                        assert h-l<=n,(a,b,l,h)
                    json.dump({'word':w,'core':Q,'buffer':{s:B[i]for s,i in dep.items()},'core_next':pp,'r':r,'lo':lo},open(f'dbreservoir-template-{n}-{k}.json','w'))
                    print('FOUND',n,k,'time',time.perf_counter()-st,'conflicts',S.accum_stats()['conflicts'],flush=True);return w
            # Block the actual core buffer assignment, not the entire successor
            # permutation; a different buffer choice may attach more orbits.
            S.add_clause([-dvar[s][d]for s,d in dep.items()]+[-z for z,(s,t)in arcs.items()if pp[s]==t])
            if time.perf_counter()-st>150:break
    print('finished best',best,'of',len(O),flush=True)
if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')))
    for lay in map(int,sys.argv[5:]):
        if solve(n,k,r,lo,lay):break
