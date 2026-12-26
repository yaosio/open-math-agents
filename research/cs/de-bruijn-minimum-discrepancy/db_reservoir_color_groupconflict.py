"""Exact color-only attachment with packed C++ contact generation and
CSR adjacency. No giant Python edge tuples or dictionaries. Each pair of
word endpoints checked once; only one witness per color pair retained."""
import sys,json,time,itertools,glob,subprocess,os,tempfile
from collections import defaultdict
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from db_reservoir_domains_fast import domains

def solve(n,k,r,lo,data,budget=40000):
    start=time.perf_counter();W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1)
    F=lambda s:s%m*k+(s//m+1)%k
    B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};nb=len(B)
    Q={int(s)for s in data['next']};core=set(data['core_orbits'])
    assert Q=={s for o in core for s in O[o]}
    cp={int(s):t for s,t in data['next'].items()};dep={int(s):ix[tuple(z)]for s,z in data['buffers'].items()}
    cycles=data['cycles'];cn={s:-(i+1)for i,cyc in enumerate(cycles)for s in cyc};assert Q==set(cn)
    root=cn[0];nodes=sorted((set(range(len(O)))-core)|set(cn.values()));nodeid={o:i for i,o in enumerate(nodes)};rootid=nodeid[root]
    shift=np.full((nb,k,k),-1,np.int32)
    for i,z in enumerate(B):
        for a in range(k):
            for c in range(k):
                t=list(z);t[a]+=1;t[c]-=1
                if t[c]>=0:shift[i,a,c]=ix[tuple(t)]
    # Optional smaller-order domains. Restrict only this pilot; a
    # failure is not an unrestricted result.
    if os.environ.get('DB_INHERIT'):
        d0=json.load(open(f'dbcolor-inherit-{n}-{k}.json'));P=d0['preferred'];R=d0['radial'];radius=int(os.environ.get('DB_RADIUS','1'));mode=os.environ.get('DB_INHERIT')
        Dfull=D;old=sum(map(len,D));D=[sorted(set(p)|{c for c in ds if R[c]<=radius}) if (mode=='union' or not p)else p for p,ds in zip(P,D)]
        if os.environ.get('DB_EXPAND'):
            extra={int(x)for x in os.environ['DB_EXPAND'].split(',')if int(x)>=0}
            rel=set(extra)
            for o in extra|core:
                for s in O[o]:
                    rel.update(oid[b*m+s%m]for b in range(k))
            for o in rel:D[o]=Dfull[o]
            print('expanded',len(rel),'orbits',flush=True)
        print('inherited domain restriction',old,'->',sum(map(len,D)),'mode',mode,'radius',radius,flush=True)
    owners=[];colors=[];groups=[]
    ids=np.full((len(O),nb),-1,np.int32);cc=np.full(L,-1,np.int32);cb=np.full(L,-1,np.int32)
    for o in nodes:
        u=nodeid[o];row=[]
        if o<0:
            row=[len(owners)];owners.append(u);colors.append(-1)
            for s in cycles[-o-1]:cc[s]=row[0];cb[s]=dep[s]
        else:
            for d in D[o]:
                c=len(owners);row.append(c);owners.append(u);colors.append(d);ids[o,d]=c
        groups.append(np.array(row,dtype=np.int32))
    owners=np.array(owners,dtype=np.int32);colors=np.array(colors,dtype=np.int32);C=len(owners);N=len(nodes);rootcolor=int(groups[rootid][0])
    if any(len(row)==0 for row in groups):return None,'MISSING BUFFER',[]
    with tempfile.TemporaryDirectory(dir='/tmp')as tmp:
        f=tmp+'/in';g=tmp+'/out'
        with open(f,'wb')as h:
            for a in [[L,k,m,len(O),nb,C],oid,cc,cb,owners,ids,shift]:np.asarray(a,dtype=np.int32).tofile(h)
        subprocess.run(['./db_color_contacts',f,g],check=True)
        E=np.fromfile(g,dtype=np.int32).reshape(-1,4)
    print('packed contact build',len(E),'edges',round(time.perf_counter()-start,3),'sec',flush=True)
    # CSR sorted by source color; retain undirected edge id for replay.
    src=np.concatenate((E[:,0],E[:,1]));dst=np.concatenate((E[:,1],E[:,0]));ei=np.tile(np.arange(len(E),dtype=np.int32),2)
    idx=np.argsort(src,kind='stable');nbh=dst[idx];eid=ei[idx];off=np.empty(C+1,np.int64);off[0]=0;np.cumsum(np.bincount(src,minlength=C),out=off[1:])
    del src,dst,ei,idx
    def neigh(c):return nbh[off[c]:off[c+1]]
    reachable=np.zeros(C,np.bool_);q=[rootcolor];reachable[rootcolor]=True
    for c in q:
        for b in neigh(c)[~reachable[neigh(c)]]:
            reachable[b]=True;q.append(int(b))
    missing=[nodes[u]for u,row in enumerate(groups)if not reachable[row].any()]
    print('reachable',len(q),'of',C,'missing',missing,'sec',round(time.perf_counter()-start,3),flush=True)
    if missing:return None,'UNREACHABLE',missing
    groups=[row[reachable[row]]for row in groups]
    # Detect all incompatible unique-parent requirements at once,
    # rather than waiting for one local UNSAT core per SAT solve.
    pargroups=defaultdict(list)
    for u,row in enumerate(groups):
        nb=set()
        for c in row:
            z=neigh(c);nb.update(map(int,z[reachable[z]]))
        if not nb:continue
        dest={int(owners[b])for b in nb}
        if len(dest)==1:pargroups[next(iter(dest))].append((u,nb))
    badtargets=set();ng=0
    for v,rows in pargroups.items():
        if len(rows)>1 and not set.intersection(*(b for u,b in rows)):
            ng+=1
            badtargets.add(nodes[v]);badtargets.update(nodes[u]for u,b in rows)
    if badtargets:
        print('simultaneous single-parent incompatible groups',ng,'targets',sorted(badtargets),flush=True)
        return None,'LOCAL_UNSAT',sorted(badtargets)
    fixed=colors<0;pool=IDPool(start_from=C+1);req=[pool.id()for u in range(N)];rev={g:nodes[u]for u,g in enumerate(req)}
    # SAT variables for ordinary colors are id+1; fixed core colors true.
    cuts=0
    with Solver(name='cadical195')as S:
        for u,row in enumerate(groups):
            if nodes[u]<0:continue
            ls=(row+1).tolist()
            for cl in CardEnc.atmost(ls,1,vpool=pool,encoding=EncType.seqcounter).clauses:S.add_clause(cl)
            S.add_clause([-req[u]]+ls)
        for c in q:
            a=neigh(c);a=a[reachable[a]]
            if fixed[a].any():continue
            # core cycle contact requirement guarded for valid local UNSAT explanation
            S.add_clause(([-req[owners[c]]]if fixed[c]else[-c-1])+(a+1).tolist())
        print('SAT setup sec',round(time.perf_counter()-start,3),flush=True)
        sizes=np.array([sum(int(off[c+1]-off[c])for c in row)for row in groups],np.int64)
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);ok=S.solve_limited(assumptions=req)
            if ok is not True:
                co=S.get_core()if ok is False else []
                if co and cuts==0:
                    conflict=sorted(rev[g]for g in co);print('incompatible required colors',conflict,flush=True)
                    return None,'LOCAL_UNSAT',conflict
                return None,'UNSAT'if ok is False else 'CAP',[cuts,S.accum_stats()['conflicts']]
            model=np.array(S.get_model()[:C]);sel=(model>0)|fixed;sel&=reachable
            assert np.count_nonzero(sel)==N
            visited=np.zeros(C,np.bool_);visited[rootcolor]=True;order=[rootcolor];parent={}
            for c in order:
                sl=slice(off[c],off[c+1]);a=nbh[sl];ids0=eid[sl];keep=sel[a]&~visited[a]
                for b,e in zip(a[keep],ids0[keep]):
                    if visited[b]:continue
                    visited[b]=True;order.append(int(b));parent[int(b)]=(c,int(e))
            if len(order)==N:
                pp=dict(cp);d=dict(dep);grown={root};swaps=[]
                for b in order[1:]:
                    a,e=parent[b];x,y,s,t=map(int,E[e])
                    if a!=x:assert a==y and b==x;s,t=t,s
                    o=nodes[owners[a]];j=nodes[owners[b]];z=int(colors[a]);zz=int(colors[b])
                    assert o in grown and j not in grown
                    if j>=0:
                        for v in O[j]:pp[v]=F(v);d[v]=zz
                    assert d[t]==shift[d[s],(s//m+1)%k,(t//m+1)%k]
                    pp[s],pp[t]=pp[t],pp[s];grown.add(j);swaps.append([o,z,j,zz,s,t])
                s=0;w=[];seen=set()
                for _ in range(L):assert s not in seen;seen.add(s);w.append(s//m);s=pp[s]
                assert s==0 and len(seen)==L
                ww=w+w[:n-1];assert len({tuple(ww[i:i+n])for i in range(L)})==L
                for a,b in itertools.combinations(range(k),2):
                    x=lo0=hi=0
                    for c in w:x+=(c==a)-(c==b);lo0=min(lo0,x);hi=max(hi,x)
                    assert hi-lo0<=n
                print('FOUND compact color attachment',n,k,'cuts',cuts,'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-start,3),flush=True)
                return {'word':w,'core':data,'swaps':swaps},'SAT',[cuts,S.accum_stats()['conflicts']]
            rem=sel&~visited
            for c0 in np.flatnonzero(rem):
                if not rem[c0]:continue
                q1=[int(c0)];rem[c0]=False
                for c in q1:
                    a=neigh(c)
                    for b in a[rem[a]]:
                        if not rem[b]:continue
                        rem[b]=False;q1.append(int(b))
                obs=np.zeros(N,np.bool_);obs[owners[q1]]=True;side=obs if sizes[obs].sum()<=sizes[~obs].sum()else ~obs
                cross=[]
                for u in np.flatnonzero(side):
                    for a in groups[u]:
                        b=neigh(a);b=b[reachable[b]&~side[owners[b]]]
                        if len(b)==0:continue
                        g=pool.id();cross.append(g)
                        if not fixed[a]:S.add_clause([-g,int(a)+1])
                        if not fixed[b].any():S.add_clause([-g]+(b+1).tolist())
                S.add_clause(cross);cuts+=1
                if cuts%200==0:print('cuts',cuts,'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-start,3),flush=True)
    return None,'CAP',[cuts,budget]

if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')));files=sorted(glob.glob(sys.argv[5]));start=time.perf_counter()
    for f in files[:int(sys.argv[6])]:
        data=json.load(open(f));print(f,flush=True)
        w,s,t=solve(n,k,r,lo,data,int(sys.argv[7])if len(sys.argv)>7 else 30000);print(s,t,'total sec',round(time.perf_counter()-start,3),flush=True)
        if w:json.dump(w,open(f'dbreservoir-color-inherited-fast-{n}-{k}.json','w'));break
