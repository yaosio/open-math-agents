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
def formula(g):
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
    for i,j in it.combinations(cells,2):
        a,b=i;c,d=j
        if a==c or a//2==c//2:continue
        e=pool.id(('E',i,j));f=pool.id(('D',i,j))
        EV[i].append(e);EV[j].append(e);DV[i].append(f);DV[j].append(f)
        by[i,c].extend([e,f]);by[j,a].extend([e,f])
        if b!=d:EE[tuple(sorted((b,d)))].append(e)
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
    return X,cl
if __name__=='__main__':
    t=time.monotonic();a,reps=types();print('types',len(a),'reps',len(reps),flush=True)
    counts={};ntot=0
    for k,g in enumerate(reps):
        X,cl=formula(g)
        with Solver(name='cadical153',bootstrap_with=cl) as s:
            ans=s.solve();counts[k]=ans
            if ans:
                m=set(s.get_model());chosen=[(a,b,c) for (a,b,c),x in X.items() if x in m]
                print('survives',k,g,chosen,flush=True)
                ntot+=1
    print('SAT types',ntot,'of',len(reps),'time',time.monotonic()-t,flush=True)
