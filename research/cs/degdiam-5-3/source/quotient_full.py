"""Label-level necessary conditions for the second GL(2,3)-size quotient.
A:6 (matched), B:8, C:16, D:24, E:24, rows
10004 / 00203 / 01130 / 00221 / 11012.
Each E has A and B labels; E-D perfect matching. C-D links at D_i
are L_i. Zero slack A->C and B->C give partitions.
"""
import itertools as it,collections,time
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
T=list(it.combinations(range(6),3))
MATCH=[(0,1),(2,3),(4,5)]
PERMS=[p for p in it.permutations(range(6)) if {tuple(sorted((p[a],p[b]))) for a,b in MATCH}==set(MATCH)]
def types():
    alltypes=[]
    def rec(start,chosen,counts):
        if len(chosen)==8:
            if counts==[4]*6:alltypes.append(tuple(chosen))
            return
        for i in range(start,len(T)):
            t=T[i]
            if any(counts[a]==4 for a in t):continue
            cnt=[c+(a in t) for a,c in enumerate(counts)]
            if any(c+7-len(chosen)<4 for c in cnt):continue
            rec(i,chosen+[t],cnt)
    rec(0,[],[0]*6)
    reps=[g for g in alltypes if all(tuple(sorted(tuple(sorted(p[a] for a in t)) for t in g))>=g for p in PERMS)]
    return alltypes,reps
def formula(g,full=False,path_checks=True):
    pool=IDPool();cl=[];X={};P=collections.defaultdict(list);L=collections.defaultdict(list)
    def eq(xs,n):
        if n>len(xs):cl.append([])
        else:cl.extend(CardEnc.equals(xs,n,vpool=pool,encoding=EncType.seqcounter).clauses)
    for a in range(6):
        here=[b for b,t in enumerate(g) if a in t];gone=sorted(set(range(8))-set(here))
        assert len(here)==len(gone)==4
        for b in here:
            for c in gone:
                x=pool.id((a,b,c));X[a,b,c]=x;L[b,c].append(x)
            eq([X[a,b,c] for c in gone],2)
            for c,d in it.combinations(gone,2):
                x,y=X[a,b,c],X[a,b,d];z=pool.id(('pair',a,b,c,d))
                cl.extend([[-z,x],[-z,y],[-x,-y,z]])
                P[c,d].append(z)
        for c in gone:eq([X[a,b,c] for b in here],2)
    # D/E overlay: between every nonmatched A pair a,a', a
    # perfect matching between their four indices. Color edges D or E.
    cells=[(a,b) for a in range(6) for b,t in enumerate(g) if a in t]
    EV=collections.defaultdict(list);DV=collections.defaultdict(list);EE=collections.defaultdict(list);by=collections.defaultdict(list)
    surplus=collections.defaultdict(list)
    for i,j in it.combinations(cells,2):
        a,b=i;c,d=j
        if a==c or a//2==c//2:continue
        e=pool.id(('E',i,j));f=pool.id(('D',i,j))
        EV[i].append(e);EV[j].append(e);DV[i].append(f);DV[j].append(f)
        by[i,c].extend([e,f]);by[j,a].extend([e,f])
        if b!=d:EE[tuple(sorted((b,d)))].append(e)
        else:cl.append([-e])
    for i in cells:
        eq(EV[i],2);eq(DV[i],2)
        for a in range(6):
            if i[0]//2!=a//2:eq(by[i,a],1)
    for b,c in it.combinations(range(8),2):
        l=L[b,c];r=L[c,b]
        # Equality of possibly different-length sums via complement padding-free:
        # sum(l) + sum(not r) == len(r).
        eq(l+[-x for x in r],len(r))
        xs=P[b,c]+l
        cl+=CardEnc.atmost(xs,2,vpool=pool,encoding=EncType.seqcounter).clauses
        # t_bc = 2 - sum(xs). If no E-edge connects the B labels,
        # t_bc must be positive. Equivalently at most one of xs.
        cl.extend(EE[b,c]+c0 for c0 in CardEnc.atmost(xs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        # B->B has exactly eight nontrivial walks for seven new labels.
        # No self return via E-E (would waste two). The duplicated target
        # relation is symmetric, hence a perfect matching of the B labels.
        z=pool.id(('B-surplus',b,c));surplus[b].append(z);surplus[c].append(z)
        eq(EE[b,c]+[-x for x in xs]+[-z],len(xs))
    for b in range(8):eq(surplus[b],1)
    if not full:return X,cl
    # Actual vertices: A0..5, B6..13, C14..29, D30..53, E54..77.
    # Reuse X variables: endpoint incidence L_i(c,r) implies X...
    F=set();V={};C0=14;D0=30;E0=54
    for a in range(0,6,2):F.add((a,a+1))
    for b in range(8):
        for r in range(2):F.add((6+b,C0+2*b+r))
    index={i:k for k,i in enumerate(cells)};ep={}
    for i in cells:
        a,b=i;k=index[i];F.update([(a,E0+k),(6+b,E0+k),(D0+k,E0+k)])
        for c in range(8):
            if (a,b,c) not in X:continue
            x=X[a,b,c];ys=[]
            for r in range(2):
                y=pool.id(('C-end',i,c,r));ys.append(y);ep[i,c,r]=y
                V[C0+2*c+r,D0+k]=y
                cl.append([-y,x])
            cl.extend([[-x,*ys],[-ys[0],-ys[1]]])
        for j in cells:
            if index[j]<=k or i[0]//2==j[0]//2:continue
            V[D0+k,D0+index[j]]=pool.id(('D',i,j))
            V[E0+k,E0+index[j]]=pool.id(('E',i,j))
    for a in range(6):
        for c in range(8):
            if a in g[c]:continue
            for r in range(2):
                ys=[ep[i,c,r] for i in cells if i[0]==a]
                eq(ys,1)
    # C matching and symmetry: pick the first occurrence of each C label
    # in the first absent A group as the endpoint 0.
    Tm=collections.defaultdict(list)
    for u,v in it.combinations(range(16),2):
        if u//2==v//2:continue
        x=pool.id(('C-match',u,v));V[C0+u,C0+v]=x
        Tm[u].append(x);Tm[v].append(x)
    for u in range(16):eq(Tm[u],1)
    for c in range(8):
        a=min(set(range(6))-set(g[c]));opts=[i for i in cells if i[0]==a]
        for k,i in enumerate(opts):
            cl.append([-ep[i,c,1]]+[X[j[0],j[1],c] for j in opts[:k]])
    # Exact B->C coverage; require each C target once from the direct,
    # matching, own L_i, or partner-of-L routes, exploiting zero slack.
    def AND(xs):
        xs=tuple(sorted(set(xs)))
        if len(xs)==1:return xs[0]
        z=pool.id(('and',xs))
        cl.extend([[-z,x] for x in xs]);cl.append([z]+[-x for x in xs])
        return z
    for b in range(8):
        for c in range(8):
            for r in range(2):
                if b==c:continue
                u=C0+2*c+r;opts=[]
                for t in range(2):
                    v=C0+2*b+t;opts.append(V[tuple(sorted((u,v)))])
                for i in cells:
                    if (i,c,r) not in ep:continue
                    x=ep[i,c,r]
                    if i[1]==b:opts.append(x)
                    if (i[0],i[1],b) in X:opts.append(AND([x,X[i[0],i[1],b]]))
                eq(opts,1)
    if not path_checks:return (F,V),cl
    # Generic exact path requirements, factoring radius two.
    A=[set() for _ in range(78)]
    for u,v in F|set(V):A[u].add(v);A[v].add(u)
    def edge(u,v):
        return V.get(tuple(sorted((u,v))),True)
    poscache={}
    def join(x,y):
        if x is False or y is False:return False
        if x is True:return y
        if y is True:return x
        if x==y:return x
        k=tuple(sorted((x,y)))
        if k not in poscache:
            z=pool.id(('path-and',k));poscache[k]=z
            cl.extend([[-z,x],[-z,y]])
        return poscache[k]
    cache={}
    def r2(u,v):
        if u==v:return True
        k=tuple(sorted((u,v)))
        if k in cache:return cache[k]
        opts=[edge(u,v)] if v in A[u] else []
        opts += [join(edge(u,w),edge(w,v)) for w in A[u]&A[v]]
        if any(x is True for x in opts):z=True
        else:
            opts=sorted(set(x for x in opts if x is not False))
            if not opts:z=False
            elif len(opts)==1:z=opts[0]
            else:
                z=pool.id(('r2',k));cl.append([-z,*opts])
        cache[k]=z;return z
    for u,v in it.combinations(range(78),2):
        if u<6 and 14<=v<54:continue # A-C and A-D partitions
        if 6<=u<14 and 14<=v<30:continue # exact B-C partition
        opts=[r2(u,v)]+[join(edge(v,w),r2(u,w)) for w in A[v]]
        if any(x is True for x in opts):continue
        cl.append(sorted(set(x for x in opts if x is not False)))
    return (F,V),cl

if __name__=='__main__':
 import sys
 from fixed_interface import bad_pairs
 alltypes,reps=types()
 for k in map(int,sys.argv[1:]):
    t=time.monotonic();(F,V),cl=formula(reps[k],full=True);print('type',k,'clauses',len(cl),'build',time.monotonic()-t,flush=True)
    with Solver(name='cadical153',bootstrap_with=cl) as sat:
        sat.conf_budget(50000);ans=sat.solve_limited();print('result',k,ans,'elapsed',time.monotonic()-t,sat.accum_stats(),flush=True)
        if ans:
            vals=set(sat.get_model());edges=F|{e for e,x in V.items() if x in vals}
            assert not bad_pairs(78,edges)
            assert max(collections.Counter(v for e in edges for v in e).values())<=5
            path='/tmp/degdiam-solution-78.txt';open(path,'w').write('78 '+str(len(edges))+'\n'+'\n'.join(f'{a} {b}' for a,b in sorted(edges))+'\n')
            print('VALID',path,flush=True);break
