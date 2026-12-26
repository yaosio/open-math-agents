"""Solve only a small, translation-invariant union of ICR label orbits in
the lifted voltage graph. A connected expanded core can then attach
remaining full ICR orbits by fixed-reservoir successor swaps, not requiring
symmetry of the final word. Exact final complete-word verifier."""
import sys,time,json,random,itertools,heapq
import numpy as np
from collections import Counter,defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_voltage_fast import qgraph_fast
from dbflow_voltage import full_components
from db_reservoir_domains import domains

def solve(n,k,C,r,lo,layers,budget,maxcore):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
    bad={i for i,a in enumerate(D)if not a} or {oid[0]}
    rel=[set()for q in O]
    for s in range(L):
        for a in range(k):rel[oid[s]].add(oid[a*m+s%m])
    core=set(bad)
    for _ in range(layers):core|=set.union(*(rel[i]for i in core))
    Q={s for i in core for s in O[i]};labs={s for s in Q if s<m}
    assert len(Q)==k*len(labs)
    V,E=qgraph_fast(k,n,C)
    # Nonnegative constant-reservoir restriction, for z = H_start -
    # histogram(label). Source potential is just before the last output
    # of the known n-letter label, so subtract shifted history and last output.
    old=len(E)
    def buffer_ok(e):
        a,b,l,z,_=e;Y,h=V[a];hc=Counter(h)
        return all(Y[(j-1)%k]-Y[j]+C[1]-hc[(j-1)%k]-(j==z)>=0 for j in range(k))
    E=[e for e in E if e[2]in labs and buffer_ok(e)]
    print('reservoir-compatible candidate arcs',old,'->',len(E),flush=True)
    # Only root SCC can participate in a connected solution.
    out=[[]for _ in V];inc=[[]for _ in V]
    for i,(a,b,l,z,r0)in enumerate(E):out[a].append(i);inc[b].append(i)
    def reach(rs,idx):
        P={0};q=[0]
        for a in q:
            for i in rs[a]:
                b=E[i][idx]
                if b not in P:P.add(b);q.append(b)
        return P
    good=reach(out,1)&reach(inc,0)
    E=[e for e in E if e[0]in good and e[1]in good]
    M=len(E);lab={l:[]for l in labs};out=[[]for _ in V];inc=[[]for _ in V]
    for i,(a,b,l,z,v)in enumerate(E,1):out[a].append(i);inc[b].append(i);lab[l].append(i)
    print('voltage core',n,k,'orbits',len(core),'of',len(O),'labels',len(labs),'V/E',len(good),len(E),flush=True)
    if any(not lab[l] and oid[l] in bad for l in lab):print('missing required label',flush=True);return None
    pool=IDPool(start_from=M+1);cl=[]
    gates={i:pool.id()for i in core}
    for i in bad:cl.append([gates[i]])
    for l,x in lab.items():
        g=gates[oid[l]]
        cl+=CardEnc.atmost(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
        cl.append([-g]+x)
        for p in x:cl.append([-p,g])
    if maxcore<len(gates):cl+=CardEnc.atmost(list(gates.values()),maxcore,vpool=pool,encoding=EncType.seqcounter).clauses
    # All pure-zero output steps, anchored at quotient root.
    paths=[]
    def back(v,shift,depth,path):
        if depth==0:
            if (V[v][1][-1]+shift)%k!=0:paths.append(path)
            return
        for i in inc[v]:
            a,b,l,z,r0=E[i-1];q=(shift-r0)%k
            if (z+q)%k==0:back(a,q,depth-1,[i]+path)
    for i in lab[0]:
        if E[i-1][0]==0:back(0,0,n-1,[i])
    opts=[]
    for path in paths:
        G={oid[E[i-1][2]]for i in path}|bad
        if len(G)>maxcore:continue
        p=pool.id();opts.append(p)
        for i in path:cl.append([-p,i])
        for g in G:cl.append([-p,gates[g]])
    if not opts:print('no pure path within core cap',flush=True);return None
    cl+=CardEnc.equals(opts,1,vpool=pool,encoding=EncType.seqcounter).clauses
    print('pure path choices',len(opts),'of',len(paths),flush=True)
    print('optional core size <=',maxcore,'cnf orig',len(cl),flush=True)
    for a,b in zip(inc,out):
        A=Counter(a);B0=Counter(b);c=A&B0;A-=c;B0-=c;aa=list(A.elements());bb=list(B0.elements())
        if aa or bb:cl+=CardEnc.equals(aa+[-j for j in bb],len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};D=[set(a)for a in D]
    shift={}
    for i,z in enumerate(B):
        for a in range(k):
            for c in range(k):
                t=list(z);t[a]+=1;t[c]-=1
                if t[c]>=0:shift[i,a,c]=ix[tuple(t)]
    # Every attached constant-buffer orbit must be in a component
    # reached by one of the core's unused default edges. Relax "unused
    # default" to any selected core label placement, yielding necessary
    # component-coverage clauses independent of exact attachment order.
    states={(o,d):i for i,(o,d)in enumerate((o,d)for o in range(len(O))for d in D[o])}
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
            if z in D[j]:yield j,z
    for (o,d),i in states.items():
        for s in O[o]:
            for j,z in contacts(s,d):
                if j!=o:joins(i,states[j,z])
    comps={o:{root(states[o,d])for d in D[o]}for o in range(len(O))}
    touch=defaultdict(list)
    for i,(a,b,l,z,rr)in enumerate(E,1):
        Y,h=V[a];hc=Counter(h)
        zz=tuple(Y[(j-1)%k]-Y[j]+C[1]-hc[(j-1)%k]-(j==z)for j in range(k))
        assert zz in ix
        cs=set()
        # Translate the entire label and its reservoir.
        letters=tuple(h)+(z,)
        for q in range(k):
            s0=sum(((c+q)%k)*k**(n-1-j)for j,c in enumerate(letters))
            d0=ix[tuple(zz[(j-q)%k]for j in range(k))]
            for j,d in contacts(s0,d0):
                if j!=oid[s0]:cs.add(root(states[j,d]))
        if cs:
            # A core swap needs its source to retain the default ICR
            # successor. Both lifted arcs must therefore be selected.
            second=letters[1];ff=tuple((t-second)%k for t in letters[1:]+(1,))
            ll=sum(t*k**(n-1-j)for j,t in enumerate(ff))
            js=[j for j in out[b]if E[j-1][2]==ll]
            assert len(js)<=1
            if js:
                j=js[0];p=pool.id()
                cl.extend([[-p,i],[-p,j]])
                for c in cs:touch[c].append(p)

    tv={c:pool.id()for c in touch}
    for c,row in touch.items():cl.append([-tv[c]]+row)
    for o,cs in comps.items():
        row=([gates[o]]if o in gates else [])+[tv[c]for c in cs if c in tv]
        if not row:print('component cover impossible',o,flush=True);return None
        cl.append(row)
    print('component cover',len(set(root(i)for i in par)),'components',len(tv),'reachable',len(O),'orbit clauses',flush=True)
    lo=[0]+list(lo)+[r-a for a in lo[::-1]]+[r]
    assert len(lo)==k+1
    H0=[n+lo[1]]+[lo[j]-lo[j-1]for j in range(1,k)]
    st=time.perf_counter();rng=random.Random(57);best=0;cuts=0
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        for it in range(100):
            left=budget-S.accum_stats()['conflicts']
            if left<=0:break
            S.conf_budget(left);ok=S.solve_limited()
            if ok is not True:print('result',ok,'conflicts',S.accum_stats()['conflicts'],'sec',time.perf_counter()-st,flush=True);break
            model=set(S.get_model());ids=[i-1 for i in range(1,M+1)if i in model]
            chosen_core={i for i,g in gates.items()if g in model};Q={s for i in chosen_core for s in O[i]}
            # Do not require the selected core itself to be connected.
            # Each expanded Euler component gives one safe cycle. An
            # outside default orbit may act as a bridge between cores.
            adj=defaultdict(list);dep={};raw_label={}
            for i in ids:
                a,b,l,z,rv=E[i];Y,h=V[a];hc=Counter(h)
                zz=tuple(Y[(j-1)%k]-Y[j]+C[1]-hc[(j-1)%k]-(j==z)for j in range(k))
                assert zz in ix
                for q in range(k):
                    u=a*k+q;v=b*k+(q+rv)%k
                    s0=sum(((c+q)%k)*k**(n-1-j)for j,c in enumerate(tuple(h)+(z,)))
                    d0=ix[tuple(zz[(j-q)%k]for j in range(k))]
                    assert s0 not in dep
                    dep[s0]=d0;adj[u].append((v,s0))
            pp={};cycles=[]
            for v in list(adj):
                if not adj[v]:continue
                stack=[(v,None)];ss=[]
                while stack:
                    u,s0=stack[-1]
                    if adj[u]:a,b=adj[u].pop();stack.append((a,b))
                    else:
                        stack.pop()
                        if s0 is not None:ss.append(s0)
                ss=ss[::-1];cycles.append(ss)
                for a,b in zip(ss,ss[1:]+ss[:1]):
                    assert a%m==b//k
                    assert shift.get((dep[a],(a//m+1)%k,b%k))==dep[b],(a,b)
                    pp[a]=b
            assert set(pp)==Q and len(pp)==len(dep)
            path=f'dbvoltage-defaultcore-{n}-{k}-{maxcore}-{it}.json'
            data={'core_orbits':sorted(chosen_core),'C':C,'r':r,'lo':lo,'buffers':{s:B[i]for s,i in dep.items()},'next':pp,'cycles':cycles}
            json.dump(data,open(path,'w'))
            print('multicore model',it,'size',len(chosen_core),'cycles',len(cycles),'conflicts',S.accum_stats()['conflicts'],flush=True)
            S.add_clause([-i-1 for i in ids])
            if time.perf_counter()-st>120:break
    print('finished models',it+1,'conflicts',S.accum_stats()['conflicts'] if False else 'see above',flush=True)
if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);C=list(map(int,sys.argv[4].split(',')));lo=list(map(int,sys.argv[5].split(',')))
    for lay in map(int,sys.argv[6:]):
        if solve(n,k,C,r,lo,2,60000,lay):break
