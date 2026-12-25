#!/usr/bin/env python3
"""Exact compact SAT encoding of long shortest plans. Literal e=2*i+sign.
No time-indexed path or reachability layers. Every state has a parity-correct
rank; feasible edges obey r(v)<=r(u)+1; marked goal has tight predecessor
chain to the marked start. Every solution is independently BFS verified.
"""
import argparse,collections,itertools,json,os,sys,time
GUARDCOUNT=int(os.environ.get("GOAL_GUARDCOUNT","0"))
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
    # If all concrete frozen contexts of a proper nonempty block are strong,
    # it is independently controllable in every outside assignment, so
    # projection/activation bounds exclude the target. Pick a witness
    # nonstrong context plus a nonempty proper closed subset therein.
    if (n==7 and L>=51) or (n==6 and L>35) or (n==5 and L>20):
        for k in range(1,n):
            for S in itertools.combinations(range(n),k):
                U=[j for j in range(n)if j not in S]
                fixed_contexts=[None]
                if n==7 and k==6 and goal is not None:
                    fixed_contexts=[0,1] if goal>>U[0]&1 else [0]
                for typ in fixed_contexts:
                    C=[V.id(('closed-slice',S,typ,u))for u in range(1<<k)]
                    F.append(C);F.append([-c for c in C])
                    B={j:V.id(('closed-context',S,typ,j))for j in U}
                    if typ is not None:
                        F.append([B[U[0]] if typ else -B[U[0]]])
                    for u in range(1<<k):
                        for i in range(k):
                            v=u^(1<<i);e=2*S[i]+(v>>i&1)
                            for j in range(k):
                                p=2*S[j]+(u>>j&1)
                                F.append([-C[u],C[v],-A[p,e]])
                            for j in U:
                                for sign in (0,1):
                                    p=2*j+sign
                                    F.append([-C[u],C[v],-A[p,e],-B[j]if sign else B[j]])
    # For a one-bit target, direct edge must be absent and its target
    # effect row nonempty. Thus its guards are a nonempty subset of
    # the other positive literals. Order that subset first modulo S_(n-1).
    if GUARDCOUNT:
        assert goal==1 and 1<=GUARDCOUNT<n and base is None
        for p in range(2*n):
            if p==1:continue
            F.append([A[p,1]if p%2 and 1<=p//2<=GUARDCOUNT else -A[p,1]])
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
    # A free permutation can place goal ones first, then sort activation
    # distances within goal-bit classes, not across them.
    if base is None:
        free_ids=list(range(2,n-1))if two_bridge else list(range(n))
        groups=[free_ids]if goal is None else [[i for i in free_ids if goal>>i&1==b]for b in (0,1)]
        if GUARDCOUNT:
            groups=[[0],list(range(1,GUARDCOUNT+1)),list(range(GUARDCOUNT+1,n))]
        for group in groups:
            for i,j in zip(group,group[1:]):
                for k in range(n):
                    for h in range(k):F.append([-D[i][k],-D[j][h]])
    if goal is not None and base is None and not two_bridge and bridges is None:
        # Reverse the directed task and complement the goal bits to restore
        # start=0. Cross-polarity count changes only for distinct variables
        # agreeing in goal. Orient each equivalence class so forward crosses
        # are no more numerous than reverse crosses.
        plus=[];minus=[]
        for (p,e),av in A.items():
            if p//2==e//2 or (goal>>(p//2)&1)!=(goal>>(e//2)&1):continue
            (plus if p%2!=e%2 else minus).append(av)
        F.extend(CardEnc.atmost(plus+[-x for x in minus],len(minus),vpool=V,encoding=EncType.seqcounter).clauses)
    # Sound necessary structural restrictions for record-scale lengths.
    known={1:1,2:3,3:7,4:15,5:29,6:39}
    if n in range(2,8) and L>max(known[k]+known[n-k] for k in range(1,n)):
        for S in range(1,(1<<n)-1):
            if S&1:F.append([v for(p,e),v in A.items()if(S>>(p//2)&1)!=(S>>(e//2)&1)])
    if goal is not None and n>=2 and L>known.get(n-1,(1<<(n-1))-1):
        for S in range(1,1<<n):
            if not(S&goal):F.append([v for(p,e),v in A.items()if S>>(p//2)&1 and not(S>>(e//2)&1)])
    need=next(k for k in range(n+1)if(n-k+1)*(1<<k)>=L+1)
    hasneg=[]
    for i in range(n):
        h=V.id(('reset',i));hasneg.append(h);xs=[A[p,2*i]for p in range(2*n)if p!=2*i]
        F.append([-h]+xs);F.extend([[-x,h]for x in xs])
    F.extend(CardEnc.atleast(hasneg,need,vpool=V,encoding=EncType.seqcounter).clauses)
    # Parity-adjusted unary order ranks, capped at the threshold.
    # K[u][t-1] means half-rank(u)>=t. Order encoding often propagates
    # difference constraints much more strongly than binary adder circuits.
    assert 1<=L<(1<<n)
    cap=[(L-u.bit_count()%2)//2 for u in range(N)]
    K=[[V.id(('ge',u,t))for t in range(1,cap[u]+1)]for u in range(N)]
    def ge(u,t):return T if t<=0 else -T if t>cap[u] else K[u][t-1]
    for u in range(N):
        F.extend([[-b,a]for a,b in zip(K[u],K[u][1:])])
    F.extend([[-x]for x in K[0]])
    for u in range(N):
        w=u.bit_count();par=w%2
        F.append([ge(u,min((w-par)//2,cap[u]))])
        for i in range(n):
            if not(u>>i&1):continue
            for k in range(w+1,n+1):
                F.append([-D[i][k-1],ge(u,min((2*k-w-par)//2,cap[u]))])
    pin=[[]for _ in range(N)];pout=[[]for _ in range(N)];E={};P={}
    optional={a for a in A if base is None or (free is not None and {a[0]//2,a[1]//2}&free)}
    if two_bridge:optional={a for a in optional if a[0]%2==a[1]%2}
    witnesses={a:[]for a in optional}
    for u in range(N):
        for i in range(n):
            v=u^(1<<i);e=2*i+(v>>i&1)
            elig=[(2*j+(u>>j&1),e)for j in range(n)]
            enabled=OR(*[A[a]for a in elig]);E[u,i]=enabled;off=u.bit_count()%2
            # r(v)<=r(u)+1 => half(v)<=half(u)+off
            for t in range(1,cap[v]+1):F.append([-enabled,-ge(v,t),ge(u,t-off)])
            if not v:continue
            edge=V.id(('path_edge',u,v));pin[v].append(edge);pout[u].append(edge);P[u,i]=edge
            F.append([-edge,enabled])
            # Tight path requires the converse inequality, including cap overflow.
            for t in range(1,cap[u]+off+1):F.append([-edge,-ge(u,t-off),ge(v,t)])
            for a in elig:
                if a not in witnesses:continue
                z=V.id(('exclusive',u,v,a));witnesses[a].append(z)
                F.extend([[-z,edge],[-z,A[a]]]);F.extend([[-z,-A[b]]for b in elig if b!=a])
    # Every zero-goal variable must be flipped on EVERY route, not just
    # the particular geodesic. Otherwise the frozen slice has dimension
    # n-1 and known diameter below L. A closed set in each such face
    # certifies unreachability independently of rank propagation.
    if goal is not None and L>known.get(n-1,(1<<(n-1))-1):
        for j in range(n):
            if goal>>j&1:continue
            U=[u for u in range(N)if not(u>>j&1)]
            C={u:V.id(('must-change-face',j,u))for u in U}
            F.append([C[0]]);F.append([-C[goal]])
            for u in U:
                for i in range(n):
                    if i==j:continue
                    F.append([-C[u],C[u^(1<<i)],-E[u,i]])
    # A monotone Hamming path whose each edge has a <=7-move repair
    # (target bit flips once, at most 2 temporary helper bits) gives a
    # route of <=7*weight(goal). Existential closed set in this small
    # macro-edge DAG certifies that no such route exists.
    if goal is not None and 7*goal.bit_count()<L:
        bits=[i for i in range(n)if goal>>i&1]
        states=[u for u in range(N)if u&~goal==0]
        C={u:V.id(('repair-closed',u))for u in states};F.append([C[0]]);F.append([-C[goal]])
        def sqpaths(s,t,j,k):
            out=[]
            def rec(u,seen,path):
                if u==t:out.append(tuple(path));return
                for b in (j,k):
                    v=u^(1<<b)
                    if v not in seen:rec(v,seen|{v},path+[E[u,b]])
            rec(s,{s},[])
            return out
        for u in states:
            for i in bits:
                if u>>i&1:continue
                v=u^(1<<i);clause_prefix=[-C[u],C[v]]
                repairs={tuple([E[u,i]])}
                for j,k in itertools.combinations([j for j in range(n)if j!=i],2):
                    for x in (u^(1<<j),u^(1<<k),u^(1<<j)^(1<<k)):
                        for a in sqpaths(u,x,j,k):
                            for b in sqpaths(x^(1<<i),v,j,k):
                                repairs.add(tuple(sorted(set(a+(E[x,i],)+b))))
                for z in repairs:F.append(clause_prefix+[-e for e in z])
    # A lexicographically least shortest flip sequence cannot contain
    # descending adjacent independent flips when the alternate diamond exists.
    # Swapping produces the same state after two legal flips at equal length.
    for u in range(N):
        for i in range(n):
            v=u^(1<<i)
            if (u,i)not in P:continue
            for j in range(i):
                if (v,j)not in P:continue
                F.append([-P[u,i],-P[v,j],-E[u,j],-E[u^(1<<j),i]])
    # Excursion necessity. Between two successive flips of i, some
    # other flip j must be disabled if i is counterfactually reverted.
    # Otherwise delete the pair, copy the intervening variable flips,
    # and obtain a strictly shorter route. Track outstanding justifications.
    Dbt=[[V.id(('justified',u,i))for i in range(n)]for u in range(N)]
    F.extend([[x]for x in Dbt[0]])
    for (u,j),pe in P.items():
        v=u^(1<<j)
        F.extend([[-pe,Dbt[u][j]],[-pe,-Dbt[v][j]]])
        for i in range(n):
            if i==j:continue
            alt=E[u^(1<<i),j]
            # If the path uses the edge, debt state is Dbt[u,i] OR not alt.
            # This removes arbitrary flag assignments; the global nonessential
            # cardinality inequality follows mathematically and is not encoded.
            F.extend([[-pe,-Dbt[v][i],Dbt[u][i],-alt],[-pe,-Dbt[u][i],Dbt[v][i]],[-pe,alt,Dbt[v][i]]])
    F.append(pout[0])
    if goal is not None:
        assert goal>0 and goal.bit_count()%2==L%2
        F.append([ge(goal,L//2)])
        F.append(pin[goal])
    for v in range(N):
        for xs in (pin[v],pout[v]):F.extend([[-a,-b]for a,b in itertools.combinations(xs,2)])
        if v==0:continue
        for x in pout[v]:F.append([-x]+pin[v])
        for x in pin[v]:
            if (v.bit_count()%2 != L%2)or(goal is not None and v!=goal):
                F.append([-x]+pout[v])
            else:F.append([-x]+pout[v]+[ge(v,L//2)])
    for a,ws in witnesses.items():F.append([-A[a]]+ws)
    R=K;M=[]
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
