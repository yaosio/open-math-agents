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
    pool=IDPool();cl=[];bv={(o,d):pool.id()for o,d in reach if o>=0}
    required={o:pool.id()for o in dom if o!=root}
    rev={g:o for o,g in required.items()}
    for o,ds in dom.items():
        if o>=0:
            row=[bv[o,d]for d in ds]
            cl+=CardEnc.atmost(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
            cl.append([-required[o]]+row)
    inc=defaultdict(list);endpoints=defaultdict(list);opts={}
    for row in edges.values():
        for e in row:
            o,d,j,z,s,v=e
            if j==root:continue
            p=pool.id();opts[p]=e
            inc[j].append(p);endpoints[s].append(p);endpoints[v].append(p)
            if j>=0:cl.append([-p,bv[j,z]])
            if o>=0:cl.append([-p,bv[o,d]])
    for j in nodes-{root}:
        if not inc[j]:return None,'NO INCOMING',j
        cl+=CardEnc.atmost(inc[j],1,vpool=pool,encoding=EncType.seqcounter).clauses
        cl.append([-required[j]]+inc[j])
    # Repeated word endpoints ARE permitted: a swap between distinct
    # cycles preserves the transfer identity regardless of current appends.
    cuts=0
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);ok=S.solve_limited(assumptions=list(required.values()))
            if ok is not True:
                co=S.get_core()if ok is False else []
                if co:print('incompatible required components',sorted(rev[g]for g in co),flush=True)
                return None,'UNSAT'if ok is False else 'CAP',[cuts,S.accum_stats()['conflicts']]
            model=set(S.get_model());chosen={opts[i][2]:i for i in opts if i in model}
            assert len(chosen)==len(nodes)-1
            children=defaultdict(list)
            for j,i in chosen.items():children[opts[i][0]].append(j)
            order=[root];seen={root}
            for a in order:
                for j in children[a]:assert j not in seen;seen.add(j);order.append(j)
            if len(order)==len(nodes):
                pp=dict(cp);d=dict(dep);grown={root};used=set()
                for j in order[1:]:
                    o,z,j,zz,s,v=opts[chosen[j]]
                    assert o in grown and j not in grown
                    if j>=0:
                        for x in O[j]:pp[x]=F(x);d[x]=zz
                    assert d[v]==shift[d[s],(s//m+1)%k,(v//m+1)%k]
                    pp[s],pp[v]=pp[v],pp[s];used.add(s);used.add(v);grown.add(j)
                s=0;w=[];seen=set()
                for _ in range(L):assert s not in seen;seen.add(s);w.append(s//m);s=pp[s]
                assert s==0 and len(seen)==L
                ww=w+w[:n-1];assert len({tuple(ww[i:i+n])for i in range(L)})==L
                for a,b in itertools.combinations(range(k),2):
                    x=lo0=hi=0
                    for c in w:x+=(c==a)-(c==b);lo0=min(lo0,x);hi=max(hi,x)
                    assert hi-lo0<=n
                print('FOUND multicore attachment',n,k,'cuts',cuts,'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-st,3),flush=True)
                return {'word':w,'core':data,'swaps':[opts[chosen[j]]for j in order[1:]]},'SAT',[cuts,S.accum_stats()['conflicts']]
            rem=set(chosen)-seen
            while rem:
                a=next(iter(rem));path=[];pos={}
                while a not in pos:
                    pos[a]=len(path);path.append(a);a=opts[chosen[a]][0]
                cyc=path[pos[a]:];P=set(cyc);q=list(cyc)
                for a in q:
                    for j in children[a]:
                        if j not in P:P.add(j);q.append(j)
                rem-=P
                cross=[i for j in P for i in inc[j]if opts[i][0]not in P]
                S.add_clause(cross);cuts+=1
    return None,'CAP',[cuts,budget]

if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')))
    files=sorted(glob.glob(sys.argv[5]));start=time.perf_counter()
    for f in files[:int(sys.argv[6])]:
        data=json.load(open(f));print(f,flush=True)
        w,s,t=solve(n,k,r,lo,data,30000);print(s,t,'total sec',round(time.perf_counter()-start,3),flush=True)
        if w:json.dump(w,open(f'dbreservoir-unsatcore-exact-{n}-{k}.json','w'));break
