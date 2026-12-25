#!/usr/bin/env python3
"""Exact compact SAT encoding of long shortest plans. Literal e=2*i+sign.
No time-indexed path or reachability layers. Every state has a parity-correct
rank; feasible edges obey r(v)<=r(u)+1; marked goal has tight predecessor
chain to the marked start. Every solution is independently BFS verified.
"""
import argparse,collections,itertools,json,os,sys,time
from pysat.solvers import Solver
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
PAPER="+1>+2 +2>+3 +3>+4 +4>+3 +4>+5 +5>+4 +5>+6 +6>+7 +7>+6 +7>+3 +2>-7 -7>+1 -1>-6 -5>-1 -2>-4 -3>-2 -4>-3 -4>-5 -5>-4 -6>-5"
def lit(st): return 2*(int(st[1:])-1)+(st[0]=='+')
def outlit(x): return ('+' if x%2 else '-')+str(x//2+1)
BASE={tuple(map(lit,a.split('>'))) for a in PAPER.split()}
def bfs(n,acts):
    dist={0:0}; par={};q=collections.deque([0])
    while q:
        s=q.popleft()
        for p,e in acts:
            if (s>>(p//2)&1)==p%2:
                v=(s&~(1<<(e//2)))|((e%2)<<(e//2))
                if v not in dist:dist[v]=dist[s]+1;par[v]=(s,p,e);q.append(v)
    g=max(dist,key=dist.get)
    return dist,g,par
def encode(n,L,goal=None,base=None,free=None,bridges=None,exact=False,two_bridge=False):
    N=1<<n;V=IDPool();F=CNF()
    T=V.id('true');F.append([T])
    def AND(*xs):
        if not xs:return T
        if len(xs)==1:return xs[0]
        z=V.id();F.extend([[-z,x] for x in xs]);F.append([z]+[-x for x in xs]);return z
    def OR(*xs):
        return -AND(*[-x for x in xs])
    def XOR(a,b):
        z=V.id();F.extend([[-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]]);return z
    def LE(a,b): # little-endian a <= b
        z=T
        for x,y in zip(a,b):
            # higher bit dominates lower prefix
            z=OR(AND(-x,y),AND(-XOR(x,y),z))
        return z
    def EQ(a,b): return AND(*[-XOR(x,y) for x,y in zip(a,b)])
    A={(p,e):V.id(('act',p,e)) for p in range(2*n) for e in range(2*n) if p!=e}
    if base is not None:
        for (p,e),v in A.items():
            if free is None or not ({p//2,e//2}&free):
                F.append([v if (p,e) in base else -v])
    if two_bridge:
        fixed={(lit("+2"),lit("-"+str(n))),(lit("-"+str(n)),lit("+1"))}
        for (p,e),v in A.items():
            if p%2!=e%2:F.append([v if (p,e) in fixed else -v])
    if bridges is not None:
        for sign in (0,1):
            xs=[v for (p,e),v in A.items() if p%2==sign and e%2!=sign]
            F.extend(CardEnc.atmost(xs,bridges,vpool=V,encoding=EncType.seqcounter).clauses)
    # Canonical disjunction guard: if a direction is unconditional, choose
    # only its self-opposite action; otherwise at most one sign per variable.
    # Avoid altering pinned base rows in neighborhood controls.
    if base is None and not two_bridge:
        for e in range(2*n):
            uncond=A[e^1,e]
            for i in range(n):
                if i==e//2:continue
                a,b=A[2*i,e],A[2*i+1,e]
                F.extend([[-uncond,-a],[-uncond,-b],[-a,-b]])
    # For a long target all variables must become true somewhere on a witness;
    # if a variable is never flipped, substitute its initial constant, yielding
    # an (n-1)-variable task. Here all-positive is a structural search restriction.
    D=[[V.id(('literal_distance',i,k)) for k in range(1,n+1)]for i in range(n)]
    for i in range(n):
        F.append(D[i])
        F.extend([[-a,-b]for a,b in itertools.combinations(D[i],2)])
        # Any initially true negative condition gives a distance-one activation.
        roots=[A[2*j,2*i+1]for j in range(n)]
        for a in roots:F.append([-a,D[i][0]])
        F.append([-D[i][0]]+roots)
        for k in range(2,n+1):
            witness=[]
            for j in range(n):
                if i==j:continue
                a=A[2*j+1,2*i+1]
                witness.append(AND(a,D[j][k-2]))
            F.append([-D[i][k-1]]+witness)
        # Directed shortest-literal-distance inequalities.
        for j in range(n):
            if i==j:continue
            a=A[2*j+1,2*i+1]
            for k in range(1,n+1):
                for h in range(k+2,n+1):F.append([-a,-D[j][k-1],-D[i][h-1]])
    # Permute indistinguishable free indices in the 2-bridge family.
    if base is None:
        free_ids=list(range(2,n-1)) if two_bridge else list(range(n))
        for i,j in zip(free_ids,free_ids[1:]):
            for k in range(n):
                for h in range(k):F.append([-D[i][k],-D[j][h]])
    # Store half-distances only; parity determined by hypercube bipartition.
    K=[[V.id(('k',s,j)) for j in range(n-1)] for s in range(N)]
    R=[([T if s.bit_count()%2 else -T]+K[s]) for s in range(N)]
    M=[V.id(('mark',s)) for s in range(N)]
    F.append([M[0]]);F.extend([[-x]for x in K[0]])
    # Fixed integer thresholds admit a direct CNF without auxiliary gates:
    # at each 1-bit in c, r must have that bit or a higher bit where c has 0.
    def ge_const(r,c,g=T):
        for j in range(n):
            if c>>j&1:F.append([-g,r[j]]+[r[h]for h in range(j+1,n)if not(c>>h&1)])
    for u in range(1,N):
        w=u.bit_count();ge_const(R[u],w)
        for i in range(n):
            if not(u>>i&1):continue
            for k in range(w+1,n+1):
                bound=2*k-w
                if bound>=(1<<n):F.append([-D[i][k-1]])
                else:ge_const(R[u],bound,D[i][k-1])
    # Unmarked states are unreachable, assign maximal parity-compatible rank.
    for u in range(N):
        F.extend([[M[u],x] for x in K[u]])
    plus=[];carryout=[]
    for u in range(N):
        carry=T;res=[]
        for x in K[u]:res.append(XOR(x,carry));carry=AND(x,carry)
        plus.append(res);carryout.append(carry)
    def guard_le(a,b,guard,overflow=-T):
        # Lex constraint a<=b, guarded by enabled and non-overflow.
        # Prefix equal variable only needed on higher bits.
        prefix=T
        for i in range(len(a)-1,-1,-1):
            x,y=a[i],b[i]
            F.append([-guard,overflow,-prefix,-x,y])
            if i:prefix=AND(prefix,-XOR(x,y))
    pred=[[]for _ in range(N)]
    pin=[[]for _ in range(N)];pout=[[]for _ in range(N)]
    # Relative inclusion-minimality: each optional action must be necessary
    # for reaching the goal. Thus along any shortest path there is an edge
    # which that action alone enables. Forced actions need not be necessary.
    optional={a for a in A if base is None or (free is not None and {a[0]//2,a[1]//2}&free)}
    if two_bridge:
        optional={a for a in optional if a[0]%2==a[1]%2}
    witnesses={a:[]for a in optional}

    for u in range(N):
        for i in range(n):
            v=u^(1<<i);e=2*i+(v>>i&1)
            enabled=OR(*[A[2*j+(u>>j&1),e]for j in range(n)])
            # Enforce exact reachability rather than arbitrary marked subset.
            F.append([-M[u],-enabled,M[v]])
            b=plus[u] if u.bit_count()%2 else K[u]
            overflow=carryout[u] if u.bit_count()%2 else -T
            guard_le(K[v],b,enabled,overflow)
            if v:
                p=V.id(('parent',u,v));pred[v].append(p)
                F.extend([[-p,enabled],[-p,M[u]],[-p,M[v]],[-p,-overflow]])
                for x,y in zip(K[v],b):F.extend([[-p,-x,y],[-p,x,-y]])
                edge=V.id(('path_edge',u,v));pin[v].append(edge);pout[u].append(edge)
                F.append([-edge,p])
                elig=[(2*j+(u>>j&1),e)for j in range(n)]
                for a in elig:
                    if a not in witnesses:continue
                    z=V.id(('exclusive',u,v,a));witnesses[a].append(z)
                    F.extend([[-z,edge],[-z,A[a]]])
                    F.extend([[-z,-A[b]]for b in elig if b!=a])

    for v in range(1,N):F.append([-M[v]]+pred[v])
    # A single tight path from start to marked goal.
    def bits(c):return [T if c>>j&1 else -T for j in range(n)]
    G={s:V.id(('goal',s)) for s in range(1,N)if goal is None or s==goal}
    F.append(list(G.values()))
    F.extend(CardEnc.atmost(list(G.values()),1,vpool=V,encoding=EncType.seqcounter).clauses)
    F.append(pout[0])
    for v in range(N):
        for xs in (pin[v],pout[v]):F.extend([[-a,-b]for a,b in itertools.combinations(xs,2)])
        if v==0:continue
        gv=G.get(v,-T)
        for x in pin[v]:F.append([-x,gv]+pout[v])
        for x in pout[v]:
            F.append([-x]+pin[v]);F.append([-x,-gv])
        if v in G:
            ok=EQ(R[v],bits(L)) if exact else LE(bits(L),R[v])
            F.extend([[-gv,M[v]],[-gv,ok],[-gv]+pin[v]])
    for a,ws in witnesses.items():F.append([-A[a]]+ws)
    return A,R,M,F
def solve(n,L,goal,base,free,bridges,solver,seconds,exact=False,two_bridge=False):
    import threading
    t=time.monotonic();A,R,M,F=encode(n,L,goal,base,free,bridges,exact,two_bridge)
    print('n',n,'bound',L,'goal',goal,'free',free,'bridges',bridges,'vars',F.nv,'clauses',len(F.clauses),flush=True)
    with Solver(name=solver,bootstrap_with=F.clauses) as s:
        timer=threading.Timer(seconds,s.interrupt);timer.daemon=True;timer.start()
        try: result=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel()
        elapsed=time.monotonic()-t
        print('SAT verdict',result,'seconds',round(elapsed,3),'stats',s.accum_stats(),flush=True)
        if result is True:
            model={x for x in s.get_model() if x>0}
            acts={a for a,v in A.items()if v in model};d,g,par=bfs(n,acts)
            assert (goal is None and d[g]>=L) or (goal in d and d[goal]>=L)
            g=g if goal is None else goal
            print('BFS verified distance',d[g],'actions',len(acts),'goal',g,'reachable',len(d),flush=True)
            print(' '.join(outlit(p)+'>'+outlit(e) for p,e in sorted(acts)),flush=True)
            if n==7 and d[g]>=51:
                path=f'answer-{d[g]}-{os.getpid()}.txt'
                with open(path,'w') as f:
                    print('vars',n,file=f)
                    for p,e in sorted(acts):print('action',outlit(p),outlit(e),file=f)
                    print('start','0'*n,file=f);print('goal',format(g,f'0{n}b')[::-1],file=f)
                print('WROTE',path,flush=True)
        return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=7);p.add_argument('--L',type=int,default=51);p.add_argument('--goal',type=int);p.add_argument('--base',action='store_true');p.add_argument('--free',type=int,nargs='*');p.add_argument('--bridges',type=int);p.add_argument('--solver',default='cadical195');p.add_argument('--seconds',type=int,default=120);p.add_argument('--exact',action='store_true');p.add_argument('--two-bridge',action='store_true');a=p.parse_args()
    if a.base:
        d,g,_=bfs(7,BASE);print('paper BFS',d[g],g,flush=True);assert d[g]==50
    solve(a.n,a.L,a.goal,BASE if a.base else None,set(a.free) if a.free is not None else None,a.bridges,a.solver,a.seconds,a.exact,a.two_bridge)
