"""Exact restricted repair: keep the common 60-vertex core, optionally
repartition selected interface regions among their original bins, and allow
all outer edges to change. Positive witnesses checked by independent BFS;
UNSAT is only a restriction. Use path DNF subsumption and shared terms.
"""
import itertools as it,json,pathlib,time,sys
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from fixed_interface import bad_pairs

REGIONS=[list(range(0,12)),list(range(12,24)),list(range(36,48)),list(range(48,60))]
def build(n,E,free,core=60,factorized=True,symmetry=True,allowed_bad=(),merge_groups=False,global_interface=False,core_full=True,closure=False,core_add=None,strong_degree=False):
    outer=set(range(core,n))
    E=set(map(tuple,E));fixed=set(E)
    variables={e for e in it.combinations(sorted(outer),2)}
    fixed={e for e in fixed if e not in variables}
    frozen_bins=[]; free_bins=[]
    groups=[free] if merge_groups and free else [[k] for k in free]
    for ks in groups:
        region=set(a for k in ks for a in REGIONS[k])
        bins={b for a,b in E if a in region and b in outer}
        assert all(a in region for a,b in E if a<core and b in bins)
        frozen_bins.extend((b,sum((a,b) in E for a in region)) for b in bins)
        for cap in sorted({sum((a,b) in E for a in region) for b in bins}):
            free_bins.append((sorted(region),sorted(b for b in bins if sum((a,b) in E for a in region)==cap)))
        fixed={e for e in fixed if not (e[0] in region and e[1] in bins)}
        variables|={(a,b) for a in region for b in bins}
    if global_interface:
        fixed={e for e in E if e[1]<core}
        variables={e for e in it.combinations(sorted(outer),2)}
        deg=Counter(a for e in fixed for a in e)
        reg=[a for a in range(core) if deg[a]<5]
        variables|={(a,b) for a in reg for b in outer}
        if core_add is not None: variables|={e for e in it.combinations(reg,2) if e not in fixed}
        frozen_bins=[];free_bins=[(reg,sorted(outer))]
    pool=IDPool()
    lit={e:pool.id(e) for e in sorted(variables)}
    B=[set() for _ in range(n)]
    A=[set() for _ in range(n)]
    inc=[[] for _ in range(n)]
    for a,b in fixed:A[a].add(b);A[b].add(a);B[a].add(b);B[b].add(a)
    for a,b in variables:B[a].add(b);B[b].add(a);inc[a].append(lit[a,b]);inc[b].append(lit[a,b])
    clauses=[];terms={};hist=Counter()
    def eq(xs,k):
        if k<0 or k>len(xs):
            clauses.append([]);return
        clauses.extend(CardEnc.equals(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for a in range(n):
        cap=5-len(A[a])
        if a<core and core_full:eq(inc[a],cap)
        else:clauses.extend(CardEnc.atmost(inc[a],cap,vpool=pool,encoding=EncType.seqcounter).clauses)
    if strong_degree:
        assert n>=77
        # deg 3 reaches at most 64. At a degree-4 root, two degree-4
        # neighbors reduce the Moore bound from 85 to 75.
        d4=[]
        for a in range(n):
            lo=max(0,4-len(A[a]))
            if len(inc[a])<lo:clauses.append([])
            elif lo:clauses+=CardEnc.atleast(inc[a],lo,vpool=pool,encoding=EncType.seqcounter).clauses
            x=pool.id(('degree4',a));d4.append(x)
            if len(A[a])==5:clauses.append([-x]);continue
            clauses.extend([[-x]+c for c in CardEnc.atmost(inc[a],4-len(A[a]),vpool=pool,encoding=EncType.seqcounter).clauses])
            if len(inc[a])<5-len(A[a]):clauses.append([x])
            else:clauses.extend([[x]+c for c in CardEnc.atleast(inc[a],5-len(A[a]),vpool=pool,encoding=EncType.seqcounter).clauses])
        for a in range(n):
            low=[]
            for b in B[a]:
                e=lit.get(tuple(sorted((a,b))))
                if e is None:low.append(d4[b])
                else:
                    y=pool.id(('low-neighbor',a,b));low.append(y)
                    clauses.extend([[-y,e],[-y,d4[b]],[-e,-d4[b],y]])
            clauses.extend([[-d4[a]]+c for c in CardEnc.atmost(low,1,vpool=pool,encoding=EncType.seqcounter).clauses])
        # A triangle at a degree-four root wastes two radius-two slots:
        # <=1+4+14+4*14=75 vertices. Any such root must have degree five.
        for a in range(n):
            for b in sorted(B[a]):
                if b<=a:continue
                for c in B[a]&B[b]:
                    if c<=b:continue
                    guard=[-lit[e] for e in ((a,b),(a,c),(b,c)) if e in lit]
                    clauses.extend(guard+[-d4[v]] for v in (a,b,c))
    for b,k in frozen_bins:eq([lit[a,b] for a in range(core) if (a,b) in variables],k)
    if core_add is not None:
        vv=[x for (a,b),x in lit.items() if b<core]
        clauses+=CardEnc.atmost(vv,core_add,vpool=pool,encoding=EncType.seqcounter).clauses
    if closure:
        assert core_add is None
        assert global_interface
        # Exact per-bin closure from all saturated core vertices.
        P=[a for a in range(core) if len(A[a])<5]
        S=[a for a in range(core) if len(A[a])==5]
        D=[];N=[]
        for a in P:
            seen={a}
            for _ in range(3):seen|=set.union(*(A[v] for v in seen))
            d=sum(1<<i for i,v in enumerate(S) if v not in seen)
            N.append(sum(1<<i for i,v in enumerate(S) if v in A[a]))
            if d:clauses.append(inc[a][:])  # at least one outer link necessary
            D.append(d if len(A[a])==4 else 0)
        cover=[sum(1<<j for j,m in enumerate(N) if m>>i&1) for i in range(len(S))]
        found={0};seen=set();full=(1<<len(P))-1
        def visit(chosen,need,cov,minimum):
            if chosen in seen:return
            seen.add(chosen)
            missing=need&~cov
            if not missing:found.add(chosen)
            if chosen.bit_count()==5:return
            cand=full&~chosen&~((1<<minimum)-1)
            if missing:cand=min((cand&cover[i] for i in range(len(S)) if missing>>i&1),key=int.bit_count)
            while cand:
                bit=cand&-cand;cand-=bit
                i=bit.bit_length()-1
                visit(chosen|bit,need|D[i],cov|N[i],minimum)
        for i in range(len(P)):visit(1<<i,D[i],N[i],i)
        groups=sorted(found)
        print('closure groups',len(groups),'states',len(seen),flush=True)
        # One allowed interface set per outer vertex, linked bidirectionally.
        gvar={}
        for b in sorted(outer):
            choose=[pool.id(('bin',b,m)) for m in groups]
            gvar[b]=choose
            eq(choose,1)
            byport=[[] for a in P]
            for m,x in zip(groups,choose):
                while m:
                    bit=m&-m;m-=bit;i=bit.bit_length()-1
                    y=lit[P[i],b];clauses.append([-x,y]);byport[i].append(x)
            for a,opts in zip(P,byport):clauses.append([-lit[a,b],*opts])
        # A full five-port bin has no outer edge, so cannot meet a pure hub
        # in <=3 if each core vertex has at most one outer neighbor.
        if all(len(A[a])>=4 for a in P):
            for b in outer:
                for d in outer:
                    if d==b:continue
                    for m,x in zip(groups,gvar[b]):
                        if m.bit_count()==5:clauses.append([-x,-gvar[d][0]])
    if symmetry:
        # If each core interface vertex has one available port, minima
        # are distinct for all nonempty bins. Otherwise lex-sort binary
        # incidence columns, permitting equality. Both are WLOG.
        for reg,bins in free_bins:
            assert global_interface or len({sum((a,b) in E for a in reg) for b in bins})==1
            if not global_interface or all(5-len(A[a])<=1 for a in reg):
                for b,d in zip(bins,bins[1:]):
                    for i,a in enumerate(reg):
                        clauses.append([-lit[a,d],*(lit[u,b] for u in reg[:i])])
            else:
                for b,d in zip(bins,bins[1:]):
                    prefix=None
                    for j,a in enumerate(reg):
                        l=lit[a,b];r=lit[a,d]
                        clauses.append(([-prefix] if prefix is not None else [])+[l,-r])
                        q=pool.id(('core-prefix',b,d,j))
                        if prefix is not None:clauses.append([-q,prefix])
                        clauses.extend([[-q,-l,r],[-q,l,-r]])
                        clauses.extend(([-prefix] if prefix is not None else [])+x for x in ([l,r,q],[-l,-r,q]))
                        prefix=q
        # Hubs with no core incidence are equivalent: lex-sort their binary
        # adjacency to all non-hub outer vertices. Hub-hub edges stay free.
        pure=[] if global_interface else [v for v in sorted(outer) if not any(a<core and b==v for a,b in E)]
        bins=sorted(outer-set(pure))
        for a,b in zip(pure,pure[1:]):
            prefix=None
            for j,v in enumerate(bins):
                l=lit[tuple(sorted((a,v)))];r=lit[tuple(sorted((b,v)))]
                # For equal prior bits require l >= r.
                clauses.append(([-prefix] if prefix is not None else [])+[l,-r])
                q=pool.id(('equal-prefix',a,b,j))
                # q iff prefix and l==r.
                if prefix is not None:clauses.append([-q,prefix])
                clauses.extend([[-q,-l,r],[-q,l,-r]])
                clauses.extend(([(-prefix)] if prefix is not None else [])+x for x in ([l,r,q],[-l,-r,q]))
                prefix=q
    def path(p):
        return tuple(sorted(lit[e] for e in (tuple(sorted(uv)) for uv in zip(p,p[1:])) if e in lit))
    def AND(t):
        if len(t)==1:return t[0]
        if t not in terms:
            x=pool.id(('path',t));terms[t]=x;clauses.extend([-x,e] for e in t)
        return terms[t]
    targets=[e for e in bad_pairs(n,fixed) if e not in set(allowed_bad)]
    t0=time.monotonic()
    if not factorized:
        for u,v in targets:
            ts=set()
            if v in B[u]:ts.add(path((u,v)))
            ts.update(path((u,a,v)) for a in B[u]&B[v])
            ts.update(path((u,a,b,v)) for a in B[u] if a!=v for b in B[a]&B[v] if b!=u)
            assert () not in ts
            keep=set()
            for t in sorted(ts,key=len):
                if not any(sub in keep for j in range(1,len(t)) for sub in it.combinations(t,j)):
                    keep.add(t)
            hist[len(keep)]+=1
            clauses.append([AND(t) for t in keep])
    else:
        # Shared 2-reachability variables, with positive implications only.
        # Each true reachability variable certifies at least one actual path.
        # This replaces cubic path enumeration/repetition by a reusable DAG.
        cache={}
        def ANDvars(t):
            if len(t)==1:return t[0]
            if t not in terms:
                x=pool.id(('join',t));terms[t]=x;clauses.extend([-x,e] for e in t)
            return terms[t]
        def edgeval(a,b):
            return lit.get(tuple(sorted((a,b))),True)
        def combine(*xs):
            if any(x is False for x in xs):return False
            t=tuple(sorted(set(x for x in xs if x is not True)))
            if not t:return True
            return ANDvars(t)
        def reach2(u,v):
            if u==v:return True
            key=tuple(sorted((u,v)))
            if key in cache:return cache[key]
            options=[]
            if v in B[u]:options.append(edgeval(u,v))
            for w in B[u]&B[v]:
                options.append(combine(edgeval(u,w),edgeval(w,v)))
            if any(x is True for x in options):
                cache[key]=True;return True
            opts=set(x for x in options if x is not False)
            if not opts:cache[key]=False;return False
            if len(opts)==1:cache[key]=next(iter(opts));return cache[key]
            x=pool.id(('reach2',key));clauses.append([-x,*sorted(opts)]);cache[key]=x;return x
        for u,v in targets:
            opts=[reach2(u,v)]
            opts.extend(combine(edgeval(v,w),reach2(u,w)) for w in B[v])
            if any(x is True for x in opts):continue
            opts=set(x for x in opts if x is not False)
            hist[len(opts)]+=1
            clauses.append(sorted(opts))
    print('n',n,'free regions',free,'edge vars',len(variables),'missing base pairs',len(targets),'path vars',len(terms),'clauses',len(clauses),'build',time.monotonic()-t0,flush=True)
    return fixed,lit,clauses

def run(n,free,limit=50000,factorized=True,symmetry=True,merge_groups=False,global_interface=False,core_full=True,core=60,dropped=(),base_n=None,closure=False,core_add=None,strong_degree=False):
    j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/f'certificates/source-nearmiss-{base_n or n}.json'))
    E=list(map(tuple,j['edges']))
    if dropped:
        keep=[a for a in range(60) if a not in dropped]
        order=keep+list(dropped)+list(range(60,base_n or n))
        perm={a:i for i,a in enumerate(order)}
        E=[tuple(sorted((perm[a],perm[b]))) for a,b in E]
        core=len(keep)
    F,L,cl=build(n,E,free,core=core,factorized=factorized,symmetry=symmetry,merge_groups=merge_groups,global_interface=global_interface,core_full=core_full,closure=closure,core_add=core_add,strong_degree=strong_degree)
    t=time.monotonic()
    with Solver(name='cadical153',bootstrap_with=cl) as sat:
        sat.conf_budget(limit);ans=sat.solve_limited()
        print('decision',n,free,'dropped',dropped,ans,'seconds',time.monotonic()-t,sat.accum_stats(),flush=True)
        if ans:
            vals=set(sat.get_model());new=F|{e for e,x in L.items() if x in vals}
            assert not bad_pairs(n,new)
            assert max(Counter(x for e in new for x in e).values())<=5
            p=f'/tmp/degdiam-solution-{n}.txt';open(p,'w').write(f'{n} {len(new)}\n'+'\n'.join(f'{a} {b}' for a,b in sorted(new))+'\n')
            print('VALID',p,flush=True)
    return ans
if __name__=='__main__':
    n=int(sys.argv[1]);free=list(map(int,sys.argv[2:]))
    run(n,free)
