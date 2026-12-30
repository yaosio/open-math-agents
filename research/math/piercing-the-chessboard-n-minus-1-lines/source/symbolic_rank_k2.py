"""Exact symbolic model of the two-ascending-strip rank-forcing test.
No finite n ceiling in --symbolic mode. Clamped event sorting compresses
constant membership runs. Z3 QF_LIRA plus bit-vectors encodes exact strip
events and rank reachability. CEGAR learns forbidden swap components.
An UNSAT result from SMT is exploratory until an independently checked proof.
"""
import argparse,itertools,time,json
import z3 as Z
from integer_transversal import solve,verify
N=5; WIDTH=25; ALL=(1<<WIDTH)-1; SMALL=sum(1<<(5*x+y) for x in range(4) for y in range(4))
S=[(x,y) for x in range(5) for y in range(5)]
def bv(x):return Z.BitVecVal(x,WIDTH)
def up(b):
    for k in (1,2,4):
        mask=sum(1<<i for i,(x,y) in enumerate(S) if y>=k)
        b=b|((b<<k)&bv(mask))
    for k in (5,10,20):b=b|(b<<k)
    return b
def down(b):
    for k in (1,2,4):
        mask=sum(1<<i for i,(x,y) in enumerate(S) if y+k<5)
        b=b|(Z.LShR(b,k)&bv(mask))
    for k in (5,10,20):b=b|Z.LShR(b,k)
    return b
def bits(v):return [i for i in range(25) if v>>i&1]
def pc(s):return 5*s[0]+s[1]
def maskof(bs):
    # concat booleans in reverse order, 1-bit each.
    return Z.Concat(*[Z.If(b,Z.BitVecVal(1,1),Z.BitVecVal(0,1)) for b in bs[::-1]])
def pick(b,m):return b&bv(m)==bv(m)
def extrema(a,b):
    x,y=S[a];u,v=S[b]
    return pc((min(x,u),min(y,v))),pc((max(x,u),max(y,v)))

def solve_component(C,U,D):
    v=bits(C);adj={i:[] for i in v};par={i:i for i in v}
    def root(i):
        while par[i]!=i:par[i]=par[par[i]];i=par[i]
        return i
    for a,b in itertools.combinations(v,2):
        mi,ma=extrema(a,b)
        if U>>mi&1 and D>>ma&1:
            par[root(a)]=root(b);adj[a].append(b);adj[b].append(a)
    comps={}
    for a in v:comps.setdefault(root(a),[]).append(a)
    for A in comps.values():
        if len(A)<3:continue
        pts=[S[i] for i in A];ans=solve(pts)
        if verify(pts,ans):continue
        # Only keep edge bits along a spanning union of shortest witness paths.
        w=[pc(p) for p in ans[1]]
        prev={w[0]:None};Q=[w[0]]
        for a in Q:
            for b in adj[a]:
                if b not in prev:prev[b]=a;Q.append(b)
        cm=um=dm=0
        for q in w[1:]:
            while prev[q] is not None:
                a=prev[q];mi,ma=extrema(a,q)
                cm|=(1<<a)|(1<<q);um|=1<<mi;dm|=1<<ma;q=a
        return cm,um,dm,ans
    return None

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--p',type=int,help='fixed p=n-4 diagnostic')
    ap.add_argument('--seconds',type=int,default=180)
    ap.add_argument('--types',choices=['any','shallow','mixed','non-diag'],default='any')
    ap.add_argument('--max-iterations',type=int,default=200)
    ap.add_argument('--learn-out')
    ap.add_argument('--preload')
    args=ap.parse_args()
    start=time.monotonic()
    sol=Z.Solver();p=Z.Int('p');sol.add(p>=3)
    if args.p:sol.add(p==args.p)
    L=[];H=[];params=[]
    for j in range(2):
        K,T=Z.Reals(f'K{j} T{j}');swap,diag=Z.Bools(f'swap{j} diag{j}')
        sol.add(K>=0)
        if args.types=='shallow':sol.add(Z.Not(swap),Z.Not(diag))
        if args.types=='non-diag':sol.add(Z.Not(diag))
        params.append((K,T,swap,diag))
        l=[];h=[]
        for i,(x,y) in enumerate(S):
            a=Z.Int(f'l{j}_{i}');b=Z.Int(f'h{j}_{i}')
            beta=Z.If(swap,x,y);diff=Z.If(swap,x-y,y-x)
            # Avoid multiplying a Real variable by ITE of integer terms:
            # each branch is a constant-coefficient linear expression.
            z=Z.If(swap,x+K*(x-y),y+K*(y-x))
            lo=T-z-K-Z.RealVal('1/2');hi=T-z+K+Z.RealVal('1/2')
            # For diagonal, T is ordinary intercept, width 1; either
            # every rank inside or none. Event endpoints clamped directly.
            isin=Z.And(diff-T>-1,diff-T<1)
            sol.add(Z.If(diag,Z.And(a==0,b==Z.If(isin,p+1,0)),
                Z.And(a-1<=lo,lo<a,b-1<hi,hi<=b)))
            l.append(a);h.append(b)
        L.append(l);H.append(h)
    if args.types=='mixed':sol.add(params[0][2]!=params[1][2],Z.Not(params[0][3]),Z.Not(params[1][3]))
    # Clamp event ranks to [0,p]. Sorting network preserves every constant
    # mask change. For fixed diagnostic p, simply use one block/rank.
    if args.p:
        cuts=list(map(Z.IntVal,range(args.p+1)))
    else:
        events=[Z.IntVal(0),p]+[Z.If(t<0,0,Z.If(t>p,p,t)) for ar in L+H for t in ar]
        m=1
        while m<len(events):m*=2
        events+= [p]*(m-len(events))
        count=0
        # bitonic sort by compare-exchange, all linear ITEs.
        k=2
        while k<=m:
            j=k//2
            while j>0:
                for i in range(m):
                    ix=i^j
                    if ix>i:
                        a,b=events[i],events[ix];lo,hi=Z.Ints(f'sortL{count} sortH{count}')
                        cond=a<=b;sol.add(lo==Z.If(cond,a,b),hi==Z.If(cond,b,a));count+=1
                        events[i],events[ix]=(lo,hi) if (i&k)==0 else (hi,lo)
                j//=2
            k*=2
        cuts=events
    def allowed(r):
        return maskof([Z.And(*[Z.Or(r<L[j][i],r>=H[j][i]) for j in range(2)]) for i in range(25)])
    blocks=[]
    for j,(a,b) in enumerate(zip(cuts,cuts[1:])):
        on=a<b;M=Z.BitVec(f'M{j}',WIDTH)
        sol.add(M==allowed(a))
        blocks.append((a,b,on,M))
    F=[bv(ALL)];Q=[bv(SMALL)]
    for i,(a,b,on,M) in enumerate(blocks):
        f=Z.BitVec(f'F{i}',WIDTH);q=Z.BitVec(f'Q{i}',WIDTH)
        sol.add(f==Z.If(on,M&up(F[-1]),F[-1]))
        sol.add(q==Z.If(on,M&bv(SMALL)&up(Q[-1]),Q[-1]))
        F.append(f);Q.append(q)
    B=[None]*(len(blocks)+1);B[-1]=bv(ALL)
    for i in range(len(blocks)-1,-1,-1):
        a,b,on,M=blocks[i];d=Z.BitVec(f'B{i}',WIDTH)
        sol.add(d==Z.If(on,M&down(B[i+1]),B[i+1]));B[i]=d
    # No chain of length p+1: one extra rank p, smaller offset state space.
    sol.add(allowed(p)&bv(SMALL)&up(Q[-1])==bv(0))
    typ=[]
    for i,(a,b,on,M) in enumerate(blocks):
        C=F[i+1]&B[i]
        # Block length 1 => one rank; >=2 first, last; >=3 interior.
        for label,guard,fp,bp in [('one',b==a+1,F[i],B[i+1]),
                                ('first',b>=a+2,F[i],B[i]),
                                ('last',b>=a+2,F[i+1],B[i+1]),
                                ('mid',b>=a+3,F[i+1],B[i])]:
            U=Z.BitVec(f'U{i}_{label}',WIDTH);D=Z.BitVec(f'D{i}_{label}',WIDTH)
            sol.add(U==up(fp),D==down(bp));typ.append((i,label,guard,C,U,D))
    learned=set()
    def add_pattern(cm,um,dm):
        for i,label,guard,C,U,D in typ:
            sol.add(Z.Not(Z.And(guard,pick(C,cm),pick(U,um),pick(D,dm))))
        learned.add((cm,um,dm))
    if args.preload:
        for cm,um,dm in json.load(open(args.preload)):add_pattern(cm,um,dm)
    print('blocks',len(blocks),'constraints',len(sol.assertions()),'build seconds',round(time.monotonic()-start,3),flush=True)
    for it in range(args.max_iterations):
        rem=args.seconds-(time.monotonic()-start)
        if rem<=0:print('TIMEOUT',it,flush=True);return
        sol.set(timeout=max(1,int(rem*1000)))
        res=sol.check()
        if res!=Z.sat:
            print('RESULT',res,'iter',it,'learned',len(learned),'seconds',round(time.monotonic()-start,3),flush=True)
            if res==Z.unknown:print(sol.reason_unknown(),flush=True)
            if res==Z.unsat:
                # exact SMT2 replay input; not a kernel-checked certificate.
                out='symbolic-rank-k2-'+(f'p{args.p}' if args.p else 'all')+'-'+args.types+'.smt2'
                open(out,'w').write(sol.to_smt2())
                print('SMT replay',out,flush=True)
            return
        mdl=sol.model();pv=mdl.eval(p).as_long();fp=mdl.eval(F[-1]).as_long()
        paramvals=[[str(mdl.eval(q,model_completion=True)) for q in a] for a in params]
        if not fp:
            print('SURVIVOR no p-chain',pv,paramvals,flush=True);return
        new={}
        for i,label,guard,C,U,D in typ:
            if not Z.is_true(mdl.eval(guard,model_completion=True)):continue
            cm,um,dm=[mdl.eval(t,model_completion=True).as_long() for t in (C,U,D)]
            bad=solve_component(cm,um,dm)
            if bad:new[bad[:3]]=bad[3]
        if not new:
            print('SURVIVOR no bad forced component',pv,paramvals,flush=True);return
        fresh=set(new)-learned
        assert fresh,('repeat model violates learned condition',new)
        for cm,um,dm in fresh:
            # A local offset witness is independent of actual rank/board.
            add_pattern(cm,um,dm)
        if args.learn_out:open(args.learn_out,'w').write(json.dumps(sorted(learned)))
        print('iter',it,'p',pv,'new patterns',len(fresh),'total',len(learned),'seconds',round(time.monotonic()-start,3),flush=True)
    print('ITERATION_LIMIT',len(learned),flush=True)
if __name__=='__main__':main()
