"""Exact forest attachment from multiple safe core cycles. Outside fixed
buffer orbits may bridge two cores. Choose parent swap per component, all
word endpoints distinct and no directed cycles. Verifies final all-label
cycle and discrepancy independently."""
import sys,json,time,itertools,glob
from collections import defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from db_reservoir_domains import domains

def solve(n,k,r,lo,data,budget=40000):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1)
    F=lambda s:s%m*k+(s//m+1)%k
    B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};D=[set(a)for a in D]
    Q={int(s)for s in data['next']};core={oid[s]for s in Q}
    assert Q=={s for o in core for s in O[o]}
    cp={int(s):t for s,t in data['next'].items()};dep={int(s):ix[tuple(z)]for s,z in data['buffers'].items()}
    cycles=data.get('cycles',[list(Q)])
    cn={s:-(i+1)for i,cyc in enumerate(cycles)for s in cyc}
    root=cn[0];nodes=(set(range(len(O)))-core)|set(cn.values());assert Q==set(cn)
    shift={}
    for i,z in enumerate(B):
        for a in range(k):
            for c in range(k):
                t=list(z);t[a]+=1;t[c]-=1
                if t[c]>=0:shift[i,a,c]=ix[tuple(t)]
    st=time.perf_counter()
    # All edges reversible, but keep source/target orientation for tree.
    # Core node has fictitious color -1; its actual per-word buffer is fixed.
    edges=defaultdict(list)
    def links(s,z,o,d):
        a=(s//m+1)%k
        for b in range(k):
            if a==b:continue
            v=((b-1)%k)*m+s%m;j=oid[v];dz=shift.get((z,a,b))
            if dz is None:continue
            if v in cn:
                j=cn[v]
                if j==o or dep[v]!=dz:continue
                yield o,d,j,-1,s,v
            elif j!=o and dz in D[j]:
                yield o,d,j,dz,s,v
    # Build only paired states reached from actual root core cycle.
    reach={(root,-1)};q=[(root,-1)]
    for o,d in q:
        if o<0:
            for s in cycles[-o-1]:
                edges[o,d].extend(links(s,dep[s],o,d))
        else:
            for s in O[o]:edges[o,d].extend(links(s,d,o,d))
        for _,_,j,z,s,v in edges[o,d]:
            if (j,z)not in reach:reach.add((j,z));q.append((j,z))
    dom=defaultdict(set)
    for o,d in reach:dom[o].add(d)
    missing=nodes-set(dom)
    print('multicore attachment',len(core),'orbits',len(cycles),'cycles','paired',len(reach),'edges',sum(map(len,edges.values())),'unreachable',len(missing),'sec',round(time.perf_counter()-st,3),flush=True)
    if missing:return None,'UNREACHABLE',sorted(missing)
    # Only color assignments are needed! Reused endpoints are safe, so
    # one representative per (parent color, child color) is enough.
    ed={};neigh=defaultdict(set)
    for row in edges.values():
        for e in row:
            o,d,j,z,s,v=e;A=(o,d);B0=(j,z)
            if (A,B0)not in ed and (B0,A)not in ed:ed[A,B0]=e
            neigh[A].add(B0);neigh[B0].add(A)
    bynode=defaultdict(list)
    for a,b in ed:
        bynode[a[0]].append((a,b));bynode[b[0]].append((a,b))
    print('unique color-pair contacts',len(ed),flush=True)
    pool=IDPool();cl=[];bv={(o,d):pool.id()for o,d in reach if o>=0}
    required={o:pool.id()for o in dom}
    reverse={g:o for o,g in required.items()}
    for o,ds in dom.items():
        if o>=0:
            row=[bv[o,d]for d in ds]
            cl+=CardEnc.atmost(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
            cl.append([-required[o]]+row)
    for A in reach:
        if any(b[0]<0 for b in neigh[A]):continue
        row=[bv[b]for b in neigh[A]if b[0]>=0]
        if A[0]>=0:row.append(-bv[A])
        else:row.append(-required[A[0]])
        cl.append(row)
    cuts=0;gates={}
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);ok=S.solve_limited(assumptions=list(required.values()))
            if ok is not True:
                co=S.get_core()if ok is False else []
                if co and cuts==0:print('incompatible required colors',sorted(reverse[g]for g in co),flush=True)
                return None,'UNSAT'if ok is False else 'CAP',[cuts,S.accum_stats()['conflicts']]
            model=set(S.get_model());sel={a for a in reach if a[0]<0 or bv[a]in model}
            assert len(sel)==len(nodes)
            a0=(root,-1);order=[a0];seen={a0};parent={}
            for a in order:
                for b in neigh[a]:
                    if b in sel and b not in seen:seen.add(b);order.append(b);parent[b]=a
            if len(order)==len(nodes):
                pp=dict(cp);d=dict(dep);grown={root};swaps=[]
                for B0 in order[1:]:
                    A=parent[B0]
                    if (A,B0)in ed:e=ed[A,B0]
                    else:
                        j,z,o,c,v,s=ed[B0,A];e=(o,c,j,z,s,v)
                    o,z,j,zz,s,v=e
                    assert o in grown and j not in grown
                    if j>=0:
                        for x in O[j]:pp[x]=F(x);d[x]=zz
                    assert d[v]==shift[d[s],(s//m+1)%k,(v//m+1)%k]
                    pp[s],pp[v]=pp[v],pp[s];grown.add(j);swaps.append(e)
                s=0;w=[];seen=set()
                for _ in range(L):assert s not in seen;seen.add(s);w.append(s//m);s=pp[s]
                assert s==0 and len(seen)==L
                ww=w+w[:n-1];assert len({tuple(ww[i:i+n])for i in range(L)})==L
                for a,b in itertools.combinations(range(k),2):
                    x=lo0=hi=0
                    for c in w:x+=(c==a)-(c==b);lo0=min(lo0,x);hi=max(hi,x)
                    assert hi-lo0<=n
                print('FOUND color-only attachment',n,k,'cuts',cuts,'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-st,3),flush=True)
                return {'word':w,'core':data,'swaps':swaps},'SAT',[cuts,S.accum_stats()['conflicts']]
            rem=sel-seen
            while rem:
                a=rem.pop();P={a};q=[a]
                for a in q:
                    for b in neigh[a]:
                        if b in rem:rem.remove(b);P.add(b);q.append(b)
                obs={a[0]for a in P};cross=[]
                side=obs if sum(len(bynode[o])for o in obs)<=sum(len(bynode[o])for o in nodes-obs) else nodes-obs
                groups=defaultdict(set)
                for a,b in (edge for o in side for edge in bynode[o]):
                    if (a[0]in obs)==(b[0]in obs):continue
                    if a[0]not in side:a,b=b,a
                    groups[a].add(b)
                # Group all crossing contacts with one source color.
                # One auxiliary per source with OR-compatible targets,
                # rather than an auxiliary for each color pair.
                for a,bs in groups.items():
                    g=pool.id();cross.append(g)
                    if a[0]>=0:S.add_clause([-g,bv[a]])
                    if not any(b[0]<0 for b in bs):S.add_clause([-g]+[bv[b]for b in bs])
                S.add_clause(cross);cuts+=1
                if cuts%50==0:print("cuts",cuts,"conflicts",S.accum_stats()["conflicts"],"sec",round(time.perf_counter()-st,3),flush=True)
    return None,'CAP',[cuts,budget]

if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')))
    files=sorted(glob.glob(sys.argv[5]));start=time.perf_counter()
    for f in files[:int(sys.argv[6])]:
        data=json.load(open(f));print(f,flush=True)
        w,s,t=solve(n,k,r,lo,data,30000);print(s,t,'total sec',round(time.perf_counter()-start,3),flush=True)
        if w:json.dump(w,open(f'dbreservoir-color-grouped-{n}-{k}.json','w'));break
