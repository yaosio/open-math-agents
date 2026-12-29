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

def build(path_checks=True,orbit_flags=False,heavy_cuts=True,lazy=False,volume_cuts=False,label_cuts=True):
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
    # Remaining relabeling of the matched A groups: jointly choose the
    # smallest orbit-normalized B triple as B0. Every permutation of A
    # preserving its matching induces (a,c)->(p(a),p(c)) on the cells.
    perms=[p for p in it.permutations(range(6)) if all(p[a]//2==p[a^1]//2 for a in range(6))]
    triples=list(it.combinations(range(24),3));orbit={}
    for t0 in triples:
        if t0 in orbit:continue
        images={tuple(sorted(idx[p[cells[i][0]],p[cells[i][1]]] for i in t0)) for p in perms}
        best=min(images)
        for z in images:orbit[z]=best
    canonical=sorted(set(orbit.values()))
    for t0 in triples:
        if orbit[t0]!=t0:cl.append([-var(6,30+i) for i in t0])
    # Each candidate B0 triple is a minimum across all B triples after
    # orbit normalization. Use monotonic threshold flags shared by all.
    flags=[pool.id(('B0-type',i)) for i in range(len(canonical))]
    eq(flags,1)
    for i,t0 in enumerate(canonical):
        cl.extend([[-flags[i],var(6,30+j)] for j in t0])
    # Prefix flags: B0 orbit rank <= r.
    prefix=[]
    for i,z in enumerate(flags):
        x=pool.id(('B0-prefix',i));prefix.append(x)
        cl.append([-z,x])
        if i:cl.extend([[-prefix[i-1],x],[-x,z,prefix[i-1]]])
        else:cl.append([-x,z])
    rank={t:i for i,t in enumerate(canonical)}
    for t0 in triples:
        r=rank[orbit[t0]]
        for b in range(1,8):
            cl.append([prefix[r]]+[-var(6+b,30+j) for j in t0])
    print('B triple orbits',len(canonical),'of',len(triples),flush=True)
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
    LC={};PT={}
    for i in range(24):
        for b in range(8):
            x,y=var(14+2*b,54+i),var(15+2*b,54+i)
            z=pool.id(('L-label',i,b));LC[i,b]=z
            cl.extend([[-x,z],[-y,z],[-z,x,y]])
    for b,c in (it.combinations(range(8),2) if label_cuts or heavy_cuts else []):
        p=[AND([LC[i,b],LC[i,c]]) for i in range(24)]
        l=[AND([var(6+b,30+i),LC[i,c]]) for i in range(24)]
        r=[AND([var(6+c,30+i),LC[i,b]]) for i in range(24)]
        t=[var(14+2*b+x,14+2*c+y) for x in range(2) for y in range(2)]
        eq(p+l+t,2);eq(p+r+t,2)
        # Unary weight count 0..4, shared across all subset inequalities.
        if heavy_cuts:
            W=[pool.id(('W-label',b,c,i)) for i in range(4)]
            eq(p+t+t+[-w for w in W],4)
            cl.extend([[-W[i],W[i-1]] for i in range(1,4)])
            PT[b,c]=W
    # Three-label incidence matrix R has row sum9 and 24 columns,
    # each of weight3; RR^T=5I+4J-P-2T. For any label subset S of
    # size s<=4, a split column contributes exactly2 crossing pairs,
    # so W=P+2T has cross weight >=4s(8-s)-2min(24,9s,9(8-s)).
    # Since every W row sums10, impose the internal weight upper bound.
    for k in ((3,4) if heavy_cuts else ()):
        for ss in it.combinations(range(8),k):
            if k==4 and 0 not in ss:continue
            cross=4*k*(8-k)-2*min(24,9*k,9*(8-k))
            terms=[x for b,c in it.combinations(ss,2) for x in PT[b,c]]
            cl+=CardEnc.atmost(terms,(10*k-cross)//2,vpool=pool,encoding=EncType.seqcounter).clauses
    # C-matching double block yields MJ=JM at all four endpoints,
    # a duplicate C target. A triangle C_x-E_i-E_j-C_x consumes all
    # four radius-three C-walk slack, so those events cannot coexist.
    for b,c in it.combinations(range(8),2):
        for r in range(2):
            m=[var(14+2*b,14+2*c+r),var(15+2*b,14+2*c+1-r)]
            for u in [14+2*b,15+2*b,14+2*c,15+2*c]:
                for a,d in F:
                    if 54<=a<d:
                        cl.append([-m[0],-m[1],-var(u,a),-var(u,d)])
    # Direct B-B coverage: only C-matching and D-D edges connect
    # different B labels within radius 3. Encode smaller factored sets.
    BBsurplus=collections.defaultdict(list)
    for b,c in it.combinations(range(8),2):
        opts=[var(14+2*b+x,14+2*c+y) for x in range(2) for y in range(2)]
        for (u,v),e in list(V.items()):
            if not (30<=u<v<54):continue
            opts.append(AND([var(6+b,u),var(6+c,v),e],heavy_cuts))
            opts.append(AND([var(6+c,u),var(6+b,v),e],heavy_cuts))
        if not heavy_cuts:cl.append(opts);continue
        extra=[pool.id(('BB-excess',b,c,k)) for k in range(4)]
        for j in range(1,4):cl.append([-extra[j],extra[j-1]])
        eq(opts+[-z for z in extra],5)
        BBsurplus[b].extend(extra);BBsurplus[c].extend(extra)
    for b in (range(8) if heavy_cuts else []):
        xs=BBsurplus[b][:]
        for (u,v),e in list(V.items()):
            if 30<=u<v<54:
                z=AND([var(6+b,u),var(6+b,v),e]);xs.extend([z,z])
        eq(xs,4)
    # Exact A->B,C,E coverage using shared A-label incidences.
    U={};W={}
    for c in range(16):
        for a in range(6):
            for table,opts in [(U,[var(14+c,54+i) for i,(d,e) in enumerate(cells) if d==a]),
                               (W,[var(14+c,54+i) for i,(d,e) in enumerate(cells) if e==a])]:
                z=pool.id(('A-incidence',table is W,c,a));table[c,a]=z
                cl.extend([[-x,z] for x in opts]);cl.append([-z,*opts])
    for a in range(6):
        for b in range(8):
            cl.append([U[2*b,a],U[2*b+1,a]]+[var(6+b,30+i) for i,(d,e) in enumerate(cells) if d==a])
        for c in range(16):
            opts=[U[c,a],U[c,a^1],W[c,a]]
            opts.extend(AND([var(14+c,14+d),U[d,a]],False) for d in range(16) if c//2!=d//2)
            cl.append(opts)
        for i,(d,e) in enumerate(cells):
            if a//2 in (d//2,e//2):continue
            cl.append([AND([var(14+c,54+i),U[c,a]],False) for c in range(16)])
    if not path_checks:return (F,V,cl,flags,canonical) if orbit_flags else (F,V,cl)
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
    covered=set()
    def demand(u,v):
        if (u,v) in covered:return
        covered.add((u,v))
        opts=[r2(u,v)]+[join(edge(v,w),r2(u,w)) for w in A[v]]
        if any(x is True for x in opts):return
        cl.append(sorted(set(x for x in opts if x is not False)))
    if lazy:return F,V,cl,flags,canonical,demand
    for u,v in it.combinations(range(78),2):
        if u<6:continue
        if 6<=u<14 and 6<=v<30:continue
        demand(u,v)
    # Radius-two volume requirements for the equitable quotient, using
    # shared positive reachability predicates. For a root in cell i,
    # m_j counts its <=2 ball in cell j. There are m_j - Q_ij - delta_ij
    # layer-two vertices there. Every new distance-three vertex in cell k
    # is reached via one of these, so m_k+sum_j Q_jk*(m_j-Q_ij-delta_ij)>=s_k.
    # Graph regular degree5 also gives radius-two ball >=21 at order78.
    Q=((1,0,0,0,4),(0,0,2,3,0),(0,1,1,0,3),(0,1,0,3,1),(1,0,2,1,1))
    cellsizes=(6,8,16,24,24);ranges=(range(6),range(6,14),range(14,30),range(30,54),range(54,78))
    def atleast(opts,need):
        need-=sum(x is True for x in opts)
        opts=[x for x in opts if x is not True and x is not False]
        if need>len(opts):cl.append([])
        elif need>0:cl.extend(CardEnc.atleast(opts,need,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i,roots in (enumerate(ranges) if volume_cuts else []):
      for u in roots:
        groups=[[r2(u,v) for v in vs] for vs in ranges]
        atleast([x for g0 in groups for x in g0],21)
        for k in range(5):
            opts=[x for j in range(5) for _ in range(Q[j][k]+(j==k)) for x in groups[j]]
            need=cellsizes[k]+sum(Q[j][k]*(Q[i][j]+(i==j)) for j in range(5))
            atleast(opts,need)
    return (F,V,cl,flags,canonical) if orbit_flags else (F,V,cl)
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
