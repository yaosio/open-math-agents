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
from db_reservoir_domains_fast import domains

def solve(n,k,r,lo,layers,budget=60000,seed=None):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1)
    F=lambda s:s%m*k+(s//m+1)%k
    bad={i for i,d in enumerate(D)if not d};rel=[set()for q in O]
    if not bad:bad={oid[0]}
    for o in set(layers):
        for s in O[o]:
            for a in range(k):rel[o].add(oid[a*m+s%m])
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
    dmin=[];dmax=[];WQ=W[Q];qi={s:i for i,s in enumerate(Q)}
    for inds in I:
        pre=(inds[0]-1)%k;end=inds[-1]
        delta=(WQ==pre).astype(np.int8)-(WQ==end).astype(np.int8)
        pref=np.cumsum(delta,axis=1)
        dmin.append(np.minimum(0,pref.min(axis=1)))
        dmax.append(np.maximum(0,pref.max(axis=1)))
    dmin=np.array(dmin).T;dmax=np.array(dmax).T
    for s in Q:
        a=lower-IH[s];b=lower+n-IH[s]
        old=np.all((IB>=a)&(IB<=b),axis=1)
        ok=np.all((IB>=a-dmin[qi[s]])&(IB<=b-dmax[qi[s]]),axis=1)
        before+=int(old.sum());after+=int(ok.sum())
        valid[s]=np.flatnonzero(ok).tolist()
        if not valid[s]:return None
    print('buffer placements',before,'->',after,'reduction',round(before/max(1,after),3),'pure',len(valid[0]),flush=True)
    # Mandatory default arcs propagate equal buffers. Contract them
    # before allocating a single SAT variable. Iterate arc/domain pruning.
    par={s:s for s in Q};vset={s:set(valid[s])for s in Q}
    def rt(s):
        while par[s]!=s:par[s]=par[par[s]];s=par[s]
        return s
    def jn(s,t):
        a,b=rt(s),rt(t)
        if a==b:return False
        par[a]=b;vset[b]&=vset[a]
        return True
    allowed={s:[s%m*k+c for c in range(k)if s%m*k+c in QS]for s in Q}
    rounds=0;oldarcs=sum(map(len,allowed.values()))
    while True:
        rounds+=1;change0=False;incoming=Counter()
        for s in Q:
            a=(s//m+1)%k;D0=vset[rt(s)];new=[]
            for t in allowed[s]:
                b=t%k;Dt=vset[rt(t)]
                if rt(s)==rt(t) and b!=a:continue
                if any(shift.get((d,a,b))in Dt for d in D0):
                    new.append(t);incoming[t]+=1
            if not new:print('empty outgoing',s,flush=True);return None
            if len(new)!=len(allowed[s]):change0=True
            allowed[s]=new
        if any(not incoming[s]for s in Q):print('empty incoming',flush=True);return None
        # Filter any source alternatives to another vertex with a unique
        # mandatory predecessor. Every vertex has exactly one predecessor.
        forced={s:row[0]for s,row in allowed.items()if len(row)==1}
        for s,row in allowed.items():
            t0=[t for t in row if incoming[t]==1]
            if len(t0)>1:print('two forced targets',s,flush=True);return None
            if t0:
                if s in forced and forced[s]!=t0[0]:return None
                forced[s]=t0[0]
        used={}
        for s,t in forced.items():
            if t in used and used[t]!=s:return None
            used[t]=s
        for s in Q:
            new=[t for t in allowed[s]if (s not in forced or forced[s]==t)and(t not in used or used[t]==s)]
            if not new:return None
            if len(new)!=len(allowed[s]):change0=True
            allowed[s]=new
        for s,t in forced.items():
            if t==F(s):
                if jn(s,t):change0=True
                if not vset[rt(s)]:print('empty merged buffer',s,t,flush=True);return None
        # Exact buffer-domain consistency in each state (over alternative
        # outgoing/incoming arcs), intersect with its contracted component.
        ins=defaultdict(set)
        for s,row in allowed.items():
            a=(s//m+1)%k;D0=vset[rt(s)];support=set()
            for t in row:
                D1=vset[rt(t)];b=t%k
                for d in D0:
                    dz=shift.get((d,a,b))
                    if dz in D1:support.add(d);ins[t].add(dz)
            q=vset[rt(s)]
            if not support:return None
            if support!=q:q.intersection_update(support);change0=True
        for s in Q:
            q=vset[rt(s)];v=q&ins[s]
            if not v:return None
            if q!=v:q.intersection_update(v);change0=True
        if not change0:break
    reps=sorted({rt(s)for s in Q});print('mandatory contraction',len(Q),'->',len(reps),'buffer assignments',after,'->',sum(len(vset[s])for s in reps),'arcs',oldarcs,'->',sum(map(len,allowed.values())),'rounds',rounds,flush=True)
    valid={s:sorted(vset[rt(s)])for s in Q}
    pool=IDPool();cl=[];drep={s:{d:pool.id()for d in valid[s]}for s in reps};dvar={s:drep[rt(s)]for s in Q}
    for ds in drep.values():cl+=CardEnc.equals(list(ds.values()),1,vpool=pool,encoding=EncType.seqcounter).clauses
    out={s:[]for s in Q};inc={s:[]for s in Q};arcs={};change=[]
    for s in Q:
        a=(s//m+1)%k
        for t in allowed[s]:
            c=t%k
            opts=[(d,shift[d,a,c])for d in valid[s]if (d,a,c)in shift and shift[d,a,c]in dvar[t]]
            if not opts:continue
            z=pool.id();arcs[z]=(s,t);out[s].append(z);inc[t].append(z)
            if c!=a:change.append(z)
            if rt(s)==rt(t) and c==a:continue
            cl.append([-z]+[dvar[s][d]for d,dt in opts])
            for d,dt in opts:cl.append([-z,-dvar[s][d],dvar[t][dt]])
    for row in list(out.values())+list(inc.values()):
        if not row:return None
        cl+=CardEnc.equals(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
    # Component coverage through actual default core edges and buffers.
    # Component scan by compact C++ union-find; do not materialize
    # millions of Python contact tuples, and do not sort edges.
    import subprocess,tempfile
    C0=sum(len(D[o])for o in range(len(O))if o not in core)
    ids=np.full((len(O),len(B)),-1,np.int32);owners=np.empty(C0,np.int32)
    t=0
    for o in range(len(O)):
        if o in core:continue
        row=sorted(D[o]);q=len(row);ids[o,row]=np.arange(t,t+q,dtype=np.int32);owners[t:t+q]=o;t+=q
    assert t==C0
    less=np.full(L,-1,np.int32)
    shr=np.full((len(B),k,k),-1,np.int32)
    for (d,a,b),v in shift.items():shr[d,a,b]=v
    with tempfile.TemporaryDirectory(dir='/tmp')as tmp:
        f=tmp+'/in';g=tmp+'/out'
        with open(f,'wb')as h:
            for v in [[L,k,m,len(O),len(B),C0],oid,less,less,owners,ids,shr]:np.asarray(v,np.int32).tofile(h)
        tic=time.perf_counter();subprocess.run(['./db_color_components',f,g,'components'],check=True)
        par=np.fromfile(g,dtype=np.int32)
    print('packed component scan sec',round(time.perf_counter()-tic,3),flush=True)
    def contacts(s,d):
        a=(s//m+1)%k
        for b in range(k):
            if a==b:continue
            v=((b-1)%k)*m+s%m;j=oid[v];z=shift.get((d,a,b))
            if z is not None and ids[j,z]>=0:yield j,z
    comps={o:set(map(int,par[ids[o,ids[o]>=0]]))for o in range(len(O))if o not in core}
    touch={};touchword=defaultdict(list)
    for s in Q:
        for d in valid[s]:
            cs={int(par[ids[j,z]])for j,z in contacts(s,d)}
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
    print('component cover',len(np.unique(par)),'components',len(tv),'reachable touch',flush=True)
    # Lock old orbit choices conditionally; when the exact seed plus new
    # orbit is impossible, release only an implicated orbit lock.
    active=set();lockorbit={};phase=[]
    if seed:
        sd={int(s):ix[tuple(z)]for s,z in seed['buffers'].items()}
        sp={int(s):t for s,t in seed['next'].items()}
        for o in seed['core_orbits']:
            row=[]
            for s in O[o]:
                assert s in QS
                if sd[s] not in dvar[s] or not any(arcs[a][1]==sp[s]for a in out[s]):row=None;break
                row.append(dvar[s][sd[s]])
                row.append(next(a for a in out[s]if arcs[a][1]==sp[s]))
            if row is None:continue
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
            json.dump(data,open(f'dbfastcomponentcore-{n}-{k}-{key}-{it}.json','w'))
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
