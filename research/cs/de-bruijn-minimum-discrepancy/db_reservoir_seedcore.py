"""Core-only reservoir SAT plus exact discrepancy-preserving attachments.
For any word s of length n, use histogram(s)+buffer z of total n+r.
All cyclic interval counts in prescribed width-n intervals. Shift/append c
changes z by +one(next(head))-one(c). Default ICR keeps z constant.
A successor swap at equal tails is safe when the two buffer vectors differ
by exactly this transfer. Does not require alphabet symmetry of chosen arcs."""
import sys,time,itertools,json,random,heapq,numpy as np
from collections import Counter,defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from db_reservoir_domains import domains

def solve(n,k,r,lo,layers,budget=60000,seed=None):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1)
    F=lambda s:s%m*k+(s//m+1)%k
    bad={i for i,d in enumerate(D)if not d};rel=[set()for q in O]
    if not bad:bad={oid[0]}
    for s in range(L):
        for a in range(k):rel[oid[s]].add(oid[a*m+s%m])
    core=set(bad)|set(layers)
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
    # Component coverage through actual default core edges and buffers.
    states={(o,d):i for i,(o,d)in enumerate((o,d)for o in range(len(O))if o not in core for d in D[o])}
    par=list(range(len(states)))
    def root(i):
        while i!=par[i]:par[i]=par[par[i]];i=par[i]
        return i
    def joins(a,b):
        a=root(a);b=root(b);par[a]=b
    def contacts(s,d):
        a=(s//m+1)%k
        for b in range(k):
            if a==b:continue
            v=((b-1)%k)*m+s%m;j=oid[v];z=shift.get((d,a,b))
            if (j,z) in states:yield j,z
    for (o,d),i in states.items():
        for s in O[o]:
            for j,z in contacts(s,d):
                if j!=o:joins(i,states[j,z])
    comps={o:{root(states[o,d])for d in D[o]}for o in range(len(O))if o not in core}
    touch={};touchword=defaultdict(list)
    for s in Q:
        for d in valid[s]:
            cs={root(states[j,z])for j,z in contacts(s,d)}
            if not cs:continue
            p=pool.id();cl.append([-p,dvar[s][d]])
            touchword[s].append(p)
            for c in cs:touch.setdefault(c,[]).append(p)
    tv={c:pool.id()for c in touch}
    for c,row in touch.items():cl.append([-tv[c]]+row)
    for o,cs in comps.items():
        row=[tv[c]for c in cs if c in tv]
        if not row:print('component missing',o,flush=True);return None
        cl.append(row)
    print('component cover',len(set(root(i)for i in par)),'components',len(tv),'reachable touch',flush=True)
    # Lock old orbit choices conditionally; when the exact seed plus new
    # orbit is impossible, release only an implicated orbit lock.
    active=set();lockorbit={};phase=[]
    if seed:
        sd={int(s):ix[tuple(z)]for s,z in seed['buffers'].items()}
        sp={int(s):t for s,t in seed['next'].items()}
        for o in seed['core_orbits']:
            row=[]
            for s in O[o]:
                assert s in QS and sd[s]in dvar[s]
                row.append(dvar[s][sd[s]])
                row.append(next(a for a in out[s]if arcs[a][1]==sp[s]))
            gate=pool.id();lockorbit[gate]=o;active.add(gate)
            for a in row:cl.append([-gate,a])
            phase.extend(row)
    print('cnf',pool.top,len(cl),'nondefault',len(change),flush=True)
    st=time.perf_counter();rng=random.Random(17);best=0
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        if phase:S.set_phases(phase)
        for it in range(150):
            left=budget-S.accum_stats()['conflicts']
            if left<=0:break
            S.conf_budget(min(left,5000 if active else left));ok=S.solve_limited(assumptions=list(active))
            if ok is not True:
                conflict=S.get_core()if ok is False else list(active)
                if conflict:
                    x=max(conflict,key=lambda g:(len(rel[lockorbit[g]]&(core-set(seed['core_orbits']))), -lockorbit[g]))
                    active.discard(x);print('release seed lock',lockorbit[x],'remaining',len(active),'conflicts',S.accum_stats()['conflicts'],flush=True);continue
                print('result',ok,'conflicts',S.accum_stats()['conflicts'],'sec',time.perf_counter()-st,flush=True);break
            model=set(S.get_model());pp={arcs[z][0]:arcs[z][1]for z in model if z in arcs}
            rem=set(Q);parts=[]
            while rem:
                s=min(rem);q=[s];rem.remove(s);t=pp[s]
                while t!=s:q.append(t);rem.remove(t);t=pp[t]
                parts.append(q)
            dep={s:next(d for d,z in dvar[s].items()if z in model)for s in Q}
            # Every selected core cycle must have a candidate default swap
            # into the single outside paired-state component. This is a
            # stronger template restriction, not a universal impossibility.
            no=[]
            for P in parts:
                ts=[p for s in P for p in touchword[s]]
                if not any(p in model for p in ts):
                    no.append(ts+[-z for s in P for z in out[s]if arcs[z][1]==pp[s]])
            if no:
                for row in no:S.add_clause(row)
                continue
            data={'core_orbits':sorted(core),'r':r,'lo':lo,'buffers':{s:B[i]for s,i in dep.items()},'next':pp,'cycles':parts}
            key="_".join(map(str,sorted(core)))
            json.dump(data,open(f'dbseedcore-{n}-{k}-{key}-{it}.json','w'))
            print('model',it,'cycles',len(parts),'conflicts',S.accum_stats()['conflicts'],flush=True)
            # Block the actual core buffer assignment, not the entire successor
            # permutation; a different buffer choice may attach more orbits.
            S.add_clause([-dvar[s][d]for s,d in dep.items()]+[-z for z,(s,t)in arcs.items()if pp[s]==t])
            if time.perf_counter()-st>150:break
    print('finished best',best,'of',len(O),flush=True)
if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')))
    core=list(map(int,sys.argv[5].split(',')))
    solve(n,k,r,lo,core,int(sys.argv[6]))
