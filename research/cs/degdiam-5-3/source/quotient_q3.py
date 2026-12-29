"""Exact third equitable quotient on (6,8,16,24,24).
Q=10004 / 00230 / 01103 / 01031 / 10211.
A->A and A->D zero slack fix the 24-cell overlay: E has one
edge per nonmatched A pair and D has a 3x3 perfect matching
for every such pair. No graph automorphism assumed.
"""
import itertools as it,collections,time
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from fixed_interface import bad_pairs

def build():
    pool=IDPool();cl=[];F=set();V={}
    def eq(xs,k):
        if k>len(xs):cl.append([])
        else:cl.extend(CardEnc.equals(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def var(a,b):
        e=tuple(sorted((a,b)))
        if e not in V:V[e]=pool.id(('edge',e))
        return V[e]
    cells=[(a,c) for a in range(6) for c in range(6) if a//2!=c//2];idx={i:k for k,i in enumerate(cells)}
    for a in range(0,6,2):F.add((a,a+1))
    for b in range(8):
        for r in range(2):F.add((6+b,14+2*b+r))
    for (a,c),i in idx.items():
        F.add((a,54+i));F.add((30+i,54+i))
        if a<c:F.add((54+i,54+idx[c,a]))
    for a,c in it.combinations(range(6),2):
        if a//2==c//2:continue
        l=[idx[a,b] for b in range(6) if a//2!=b//2 and b!=c]
        r=[idx[c,b] for b in range(6) if c//2!=b//2 and b!=a]
        assert len(l)==len(r)==3
        for i in l:eq([var(30+i,30+j) for j in r],1)
        for j in r:eq([var(30+i,30+j) for i in l],1)
    for i in range(24):
        eq([var(6+b,30+i) for b in range(8)],1)
        eq([var(14+c,54+i) for c in range(16)],2)
    for b in range(8):eq([var(6+b,30+i) for i in range(24)],3)
    for c in range(16):eq([var(14+c,54+i) for i in range(24)],3)
    for c in range(16):eq([var(14+c,14+d) for d in range(16) if d//2!=c//2],1)
    # B-C exact partition. No L_i can use both C endpoints of a B pair,
    # nor any member of its own B label (direct distance-one duplicate).
    for i in range(24):
        for b in range(8):
            x=var(6+b,30+i);y=var(14+2*b,54+i);z=var(15+2*b,54+i)
            cl.extend([[-x,-y],[-x,-z],[-y,-z]])
    # Sort B labels by minimum incident D index, and C members by first E slot.
    for b in range(7):
        for i in range(24):
            cl.append([-var(6+b+1,30+i)]+[var(6+b,30+j) for j in range(i)])
    for b in range(8):
        for i in range(24):
            cl.append([-var(15+2*b,54+i)]+[var(14+2*b,54+j) for j in range(i)])
    # Exact B->C partition using two-/three-step paths.
    both={}
    def AND(xs,exact=True):
        xs=tuple(sorted(set(xs)));key=(exact,xs)
        if len(xs)==1:return xs[0]
        if key not in both:
            x=pool.id(('and',key));both[key]=x
            cl.extend([[-x,y] for y in xs])
            if exact:cl.append([x]+[-y for y in xs])
        return both[key]
    for b in range(8):
        for c in range(16):
            if c//2==b:continue
            u=14+c;opts=[var(14+2*b,u),var(15+2*b,u)]
            for i in range(24):
                x=var(u,54+i);e=var(6+b,30+i)
                opts.append(AND([x,e]))
                # B->C_b->E_i->u. Two endpoints cannot both attach,
                # but count separately for exact partition.
                for r in range(2):
                    opts.append(AND([x,var(14+2*b+r,54+i)]))
            eq(opts,1)
    # Redundant label-level identities derived by summing the exact
    # B->C endpoint partitions over each two-member C block.
    LC={}
    for i in range(24):
        for b in range(8):
            x,y=var(14+2*b,54+i),var(15+2*b,54+i)
            z=pool.id(('L-label',i,b));LC[i,b]=z
            cl.extend([[-x,z],[-y,z],[-z,x,y]])
    for b,c in it.combinations(range(8),2):
        p=[AND([LC[i,b],LC[i,c]]) for i in range(24)]
        l=[AND([var(6+b,30+i),LC[i,c]]) for i in range(24)]
        r=[AND([var(6+c,30+i),LC[i,b]]) for i in range(24)]
        t=[var(14+2*b+x,14+2*c+y) for x in range(2) for y in range(2)]
        eq(p+l+t,2);eq(p+r+t,2)
    A=[set() for _ in range(78)]
    for u,v in F|set(V):A[u].add(v);A[v].add(u)
    def edge(u,v):return V.get(tuple(sorted((u,v))),True)
    def join(a,b):
        if a is False or b is False:return False
        if a is True:return b
        if b is True:return a
        return AND([a,b],False)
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
            else:z=pool.id(('r2',k));cl.append([-z,*opts])
        cache[k]=z;return z
    for u,v in it.combinations(range(78),2):
        if u<6 and (v<6 or 30<=v<54):continue
        if 6<=u<14 and 14<=v<30:continue
        opts=[r2(u,v)]+[join(edge(v,w),r2(u,w)) for w in A[v]]
        if any(x is True for x in opts):continue
        cl.append(sorted(set(x for x in opts if x is not False)))
    return F,V,cl
if __name__=='__main__':
    t=time.monotonic();F,V,cl=build();print('vars',len(V),'clauses',len(cl),'build',time.monotonic()-t,flush=True)
    with Solver(name='cadical153',bootstrap_with=cl) as s:
        s.conf_budget(100000);ans=s.solve_limited();print('result',ans,time.monotonic()-t,s.accum_stats(),flush=True)
        if ans:
            vals=set(s.get_model());E=F|{e for e,x in V.items() if x in vals}
            assert not bad_pairs(78,E)
            assert set(collections.Counter(v for e in E for v in e).values())=={5}
            path='/tmp/degdiam-solution-78.txt';open(path,'w').write('78 '+str(len(E))+'\n'+'\n'.join(f'{a} {b}' for a,b in sorted(E))+'\n')
            print('VALID',path,flush=True)
