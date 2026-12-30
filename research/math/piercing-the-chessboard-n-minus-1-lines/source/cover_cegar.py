"""Two-stage counterexample search for a fixed board, no full-cover enumeration.
Stage 1 selects k actual ascending strips, encodes ALL p+1-chain obstructions
via offset reachability. Stage 2 solves exact anchored descending coloring.
UNSAT assumptions give a point-core: every future ascending family must
cover at least one core/anchor point. This is a necessary hitting clause,
independent of subsequent chosen reference chain. Search statuses diagnostic
unless accompanied by proof and independent replay.
"""
import argparse,itertools,time,random,json
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from affine_traces import traces
from monotone_chain_obstruction import ascending,rank_forcing,chainlen
from integer_transversal import solve,verify
# avoid importing z3 from reference_color_cover
from reference_pair_cnf import comparable,feasible,longest

def desc_cover(U,n,p,budget=20000):
    A=longest(U,n);q=len(A)
    if q>p:return 'cut',A,0
    if not U:return 'sat',[],0
    V=sorted(U);I={v:i for i,v in enumerate(V)};N=len(V)
    C=lambda i,j:1+i*p+j
    act=lambda i:1+N*p+i
    solver=Solver(name='cadical195')
    domains=[]
    for i,v in enumerate(V):
        D=[j for j in range(p) if j>=q or not comparable(v,A[j])]
        domains.append(D)
        solver.add_clause([-act(i)]+[C(i,j) for j in D])
        for j,l in itertools.combinations(D,2):solver.add_clause([-C(i,j),-C(i,l)])
        for j in range(p):
            if j not in D:solver.add_clause([-C(i,j)])
    # Have every anchor available, fixed to its own line. All anchors
    # must appear in any resulting point cut even if no assumption core uses them.
    for j,v in enumerate(A):solver.add_clause([C(I[v],j)]);solver.add_clause([act(I[v])])
    for i,j in itertools.combinations(range(N),2):
        a,b=V[i],V[j];cmp=comparable(a,b)
        for l in set(domains[i])&set(domains[j]):
            if cmp or (l<q and not feasible((a,b,A[l]))):
                solver.add_clause([-act(i),-act(j),-C(i,l),-C(j,l)])
    assumptions=[act(i) for i in range(N) if V[i] not in A]
    learned=0
    for it in range(500):
        # Cadical solve_limited conflict budgets may not be supported for
        # every build; use conservative conflict budget when available.
        solver.conf_budget(budget)
        r=solver.solve_limited(assumptions=assumptions)
        if r is None:solver.delete();return 'unknown',None,learned
        if not r:
            core=solver.get_core() or []
            Q=set(A)|{V[v-1-N*p] for v in core}
            assert Q<=set(V)
            # Minimize only cheaply; every reduced core independently checked.
            for a in list(core)[:12]:
                if len(core)<=4:break
                S=[i for i in core if i!=a]
                solver.conf_budget(2000)
                if solver.solve_limited(assumptions=S) is False:core=solver.get_core() or []
            Q=set(A)|{V[v-1-N*p] for v in core}
            solver.delete()
            return 'cut',sorted(Q),learned
        model=set(solver.get_model());G=[[] for _ in range(p)]
        for i,v in enumerate(V):
            D=[j for j in domains[i] if C(i,j) in model];assert len(D)==1
            G[D[0]].append(v)
        bad=0;ans=[]
        for j,g in enumerate(G):
            fit=solve(g)
            if verify(g,fit):ans.append((g,fit[1]));continue
            typ,T=fit;assert typ=='triple'
            ix=[I[v] for v in T]
            solver.add_clause([-act(i) for i in ix]+[-C(i,j) for i in ix]);learned+=1;bad+=1
        if not bad:solver.delete();return 'sat',ans,learned
    solver.delete();return 'unknown',None,learned

def prep(n,k,minimal=False, lazy_subboards=False):
    N=n-1;p=n-2-k
    F=sorted((m for m in traces(n)[0] if ascending(m,n)),key=int.bit_count,reverse=True)
    center=sum(1<<(y*n+x) for y in range(1,N) for x in range(1,N))
    if minimal:F=[m for m in F if m&center]
    G=[]
    for m in F:
        if not any(m&~q==0 for q in G):G.append(m)
    # Stage1 vars: each selected maximal trace, and union indicators
    t=len(G);nv=t+n*n
    cover=[[] for _ in range(n*n)]
    s=Solver(name='cadical195')
    def new():
        nonlocal nv;nv+=1;return nv
    def card(lits,bound,atleast=False):
        nonlocal nv
        if atleast:
            if bound<=0:return
            c=CardEnc.atleast(lits,bound=bound,top_id=nv,encoding=EncType.seqcounter)
        else:
            if bound>=len(lits):return
            c=CardEnc.atmost(lits,bound=bound,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,c.nv)
        for z in c.clauses:s.add_clause(z)
    card(list(range(1,t+1)),k);card(list(range(1,t+1)),k,True)
    for i,m in enumerate(G,1):
        b=m
        while b:
            l=b&-b;b-=l;j=l.bit_length()-1
            cover[j].append(i)
            s.add_clause([-i,t+j+1])
    for j,L in enumerate(cover):s.add_clause([-t-j-1]+L)
    def y(x,y):return t+n*y+x+1
    if minimal:s.add_clause([y(0,0)]);s.add_clause([y(N,N)])
    # Mandatory per-ascending-diagonal residual capacity.
    for d in range(-N,N+1):
        row=[y(x,z) for x in range(n) for z in range(n) if x-z==d]
        card(row,len(row)-p,True)
    # Each 15x15 subboard requires at least14 total lines (known n<=15).
    # At most n-16 chosen asc traces can miss each such subboard.
    if n>=15 and not lazy_subboards:
        for dx in range(n-14):
            for dy in range(n-14):
                mask=sum(1<<(n*z+x) for z in range(dy,dy+15) for x in range(dx,dx+15))
                L=[i for i,m in enumerate(G,1) if not (m&mask)]
                if n>=16 and n-16<k:card(L,n-16)
    # Exact forward reachability implications for ALL chains of length p+1,
    # using (k+2)x(k+2) offset states. R is reachability; Uup is upward
    # closure (one-way implications suffice for obstruction).
    W=n-p # p+1 chain rank r=0..p with offsets 0..n-1-p=W-1.
    prev=None
    for r in range(p+1):
        R=[[new() for b in range(W)] for a in range(W)]
        Up=[[new() for b in range(W)] for a in range(W)]
        for a in range(W):
            for b in range(W):
                hit=y(r+a,r+b)
                if prev is None:s.add_clause([hit,R[a][b]])
                else:s.add_clause([hit,-prev[a][b],R[a][b]])
                s.add_clause([-R[a][b],Up[a][b]])
                if a:s.add_clause([-Up[a-1][b],Up[a][b]])
                if b:s.add_clause([-Up[a][b-1],Up[a][b]])
        prev=Up
    for a in range(W):
        for b in range(W):s.add_clause([-prev[a][b]])
    print('stage1 traces',t,'vars',nv,'clauses',s.nof_clauses(),'minimal conditional',minimal,flush=True)
    return G,cover,s,nv

def main():
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('k',type=int);ap.add_argument('--seconds',type=int,default=120);ap.add_argument('--minimal',action='store_true');ap.add_argument('--out');a=ap.parse_args()
    st=time.monotonic();n,k=a.n,a.k;p=n-k-2
    G,cover,S,nv=prep(n,k,a.minimal);t=len(G);full=(1<<(n*n))-1;cuts=[];counts={'chain':0,'pair':0,'unknown':0}
    # Prefer long traces with more coverage; still exact search.
    phase=sorted(range(t),key=lambda i:G[i].bit_count(),reverse=True)[:k]
    S.set_phases([i+1 for i in phase])
    for it in range(10000):
        if time.monotonic()-st>a.seconds:break
        S.conf_budget(50000)
        r=S.solve_limited()
        if r is None:print('stage1 UNKNOWN',it,'seconds',round(time.monotonic()-st,2));break
        if not r:print('stage1 UNSAT (conditional if minimal)',it,'seconds',round(time.monotonic()-st,2));break
        M=set(S.get_model());sel=[i for i in range(1,t+1) if i in M];assert len(sel)==k
        U_mask=full
        for i in sel:U_mask&=~G[i-1]
        U={(x,y) for y in range(n) for x in range(n) if U_mask>>(y*n+x)&1}
        h=chainlen(U_mask,n);assert h<=p
        # Full reference pair/triangle stage. Cores are proof-based SAT
        # assumptions. Permanent learned clause never relies on max chain
        # being unchanged: retaining its fixed anchors is sufficient.
        typ,Q,learned=desc_cover(U,n,p)
        if typ=='sat':
            asc=[]
            for i in sel:
                m=G[i-1];pts=[(x,y) for y in range(n) for x in range(n) if m>>(y*n+x)&1]
                fit=solve(pts);assert verify(pts,fit);asc.append((pts,fit[1]))
            print('COUNTEREXAMPLE candidate',n,k,'ascending',asc,'descending',Q,flush=True)
            if a.out:json.dump({'n':n,'k':k,'ascending':asc,'descending':Q},open(a.out,'w'))
            return
        if typ=='unknown':
            print('stage2 UNKNOWN',it,'height',h,'learned',learned,flush=True);counts['unknown']+=1;break
        assert Q and set(Q)<=U
        cl=[t+n*y+x+1 for x,y in Q]
        S.add_clause(cl);cuts.append(Q);counts['pair']+=1
        if it%5==0:print('iteration',it,'U',len(U),'height',h,'core',len(Q),'learned triples',learned,'seconds',round(time.monotonic()-st,2),flush=True)
        if a.out and it%10==0:json.dump({'n':n,'k':k,'cuts':cuts,'counts':counts},open(a.out,'w'))
    print('DONE',counts,'seconds',round(time.monotonic()-st,2),flush=True)
    if a.out:json.dump({'n':n,'k':k,'cuts':cuts,'counts':counts,'status':'exploratory'},open(a.out,'w'))
if __name__=='__main__':main()
