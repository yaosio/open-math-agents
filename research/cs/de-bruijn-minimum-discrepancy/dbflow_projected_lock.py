"""Lock disjoint cyclic-permutation blocks covering distinct triples as
balanced embedding options; leave repeated words and unlocked blocks free.
Incrementally release gates via exact UNSAT cores or bounded heuristic caps.
No UNSAT conclusion unless all locks released and proof exact."""
import itertools,time,json,sys,numpy as np
from collections import defaultdict,Counter
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_hall import graph,classdata
from dbflow_hall_sat import preprocess

def solve(k,T,oldproj,budget=100000):
    V,E=graph(k,3,T);D,r=preprocess(V,E,k,3)
    if D is None:return None,r,[]
    V,E,cls,true,it,old=D;N=k**3;M=len(E)
    reps={r for r,s in cls.values()};idx={r:i+1 for i,r in enumerate(sorted(reps))}
    expr=[-idx[r]if s else idx[r]for r,s in cls.values()]
    pool=IDPool(start_from=len(idx)+1);C=[];lab=[[]for _ in range(N)];out=[{}for _ in V];inn=[[]for _ in V]
    for i,(a,b,l,c)in enumerate(E):lab[l].append(i);out[a][l]=i;inn[b].append(i)
    for i in true:C.append([expr[i]])
    for row in lab:C+=CardEnc.equals([expr[i]for i in row],1,vpool=pool,encoding=EncType.seqcounter).clauses
    for a,b in zip(inn,out):
        A=Counter(expr[i]for i in a);B=Counter(expr[i]for i in b.values());com=A&B;A-=com;B-=com
        aa=list(A.elements());bb=list(B.elements());ls=aa+[-j for j in bb]
        if ls:C+=CardEnc.equals(ls,len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    gates={};frozen=set();embcount=0
    groups=defaultdict(list)
    for l in range(N):
        a,b,c=l//(k*k),(l//k)%k,l%k
        if max(a,b,c)>=k-1:continue
        pot=oldproj[(a,b,c)]
        allowed=[i for i in lab[l]if V[E[i][0]][0][:-1]==pot]
        if allowed:groups[(a,b)].append((l,allowed))
    for hist,rows in groups.items():
        gate=pool.id();gates[gate]=rows;frozen.add(gate)
        for l,allowed in rows:C.append([-gate]+[expr[i]for i in allowed])
        embcount+=len(rows)
    initial=len(frozen);print('locked',initial,'of',(k-1)**2,'old labels',embcount,'vars',len(idx),'edges',M,flush=True)
    cuts=0;iters=0;caprelease=0;unsatrelease=0
    with Solver(name='cadical195',bootstrap_with=C)as S:
        while iters<100 and S.accum_stats()['conflicts']<budget:
            iters+=1;S.conf_budget(min(10000,budget-S.accum_stats()['conflicts']))
            r=S.solve_limited(assumptions=list(frozen))
            if r is False:
                core=S.get_core()
                if not core:return None,'UNSAT',[initial,len(frozen),unsatrelease,caprelease,cuts,S.accum_stats()['conflicts']]
                # Unlock a gate in the core whose embedding domain is smallest.
                g=min(core,key=lambda e:len(gates[e]));frozen.discard(g);unsatrelease+=1
                continue
            if r is None:
                if frozen:g=min(frozen,key=lambda e:len(gates[e]));frozen.discard(g);caprelease+=1
                else:break
                continue
            mod=set(S.get_model());selected=[i for i,e in enumerate(expr)if e in mod]
            assert len(selected)==N
            adj=defaultdict(list);und=defaultdict(set)
            for i in selected:a,b,l,z=E[i];adj[a].append(i);und[a].add(b);und[b].add(a)
            rem=set(und);parts=[]
            while rem:
                q=[next(iter(rem))];rem.remove(q[0])
                for v in q:
                    for u in und[v]:
                        if u in rem:rem.remove(u);q.append(u)
                parts.append(set(q))
            if len(parts)==1:
                stack=[(0,None)];word=[]
                while stack:
                    a,z=stack[-1]
                    if adj[a]:i=adj[a].pop();u,b,l,c=E[i];stack.append((b,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:2];assert len(w)==N and len({tuple(ww[i:i+3])for i in range(N)})==N
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=3
                return w,'SAT',[initial,len(frozen),unsatrelease,caprelease,cuts,S.accum_stats()['conflicts']]
            for A in parts:
                if 0 in A:continue
                internal=[];outgoing=[]
                for a in A:
                    for i in out[a].values():
                        (internal if E[i][1]in A else outgoing).append(expr[i])
                for x in set(internal):S.add_clause([-x]+list(set(outgoing)))
                cuts+=1
    return None,'CAP',[initial,len(frozen),unsatrelease,caprelease,cuts,budget]


def fromword(w,k,n=3):
    ww=w+w[:n-1];N=len(w);i=next(i for i in range(N)if ww[i:i+n]==[0]*n);w=w[i:]+w[:i]
    P=np.zeros(k,dtype=int);rows=[];proj={}
    for i,a in enumerate(w):
        l=tuple(w[(i+j)%N]for j in range(1-n,1))
        x=tuple(int(P[0]-P[b])for b in range(1,k));proj[l]=x;rows.append(x);P[a]+=1
    x=np.array(rows);T=-(x[:,:,None]-x[:,None,:]).min(axis=0)
    return T,proj
def extensions(T,n=3):
    m=len(T);U=np.zeros((m+1,m+1),dtype=np.int8);U[:m,:m]=T
    for col in itertools.product(range(n+1),repeat=m):
        U[:m,m]=col;U[m,:m]=n-U[:m,m]
        if all(U[i,j]+U[j,l]>=U[i,l]for i,j,l in itertools.permutations(range(m+1),3)):yield U.copy(),col
if __name__=='__main__':
    k=int(sys.argv[1]);budget=int(sys.argv[2]);path=sys.argv[3]
    w=json.load(open(path));w=w['word']if isinstance(w,dict)else w
    T,proj=fromword(w,k-1);xs=list(extensions(T));print('extensions',len(xs),flush=True)
    def rank(uc):
        U,col=uc
        # number of integer potential states in same anchored box
        vals=np.array(list(itertools.product(range(4),repeat=k-1)),dtype=np.int8)
        ok=np.ones(len(vals),dtype=bool)
        for i,j in itertools.combinations(range(k-1),2):
            d=vals[:,i]-vals[:,j];ok &= (d>=-U[i,j])&(d<=3-U[i,j])
        return int(ok.sum())
    t=time.perf_counter()
    for U,col in sorted(xs,key=rank):
        w,r,stats=solve(k,U,proj,budget)
        print(k,col,r,stats,'seconds',round(time.perf_counter()-t,3),flush=True)
        if w:json.dump({'T':U.tolist(),'word':w},open(f'dbflow-projected-lock-{k}.json','w'));break
        if time.perf_counter()-t>240:break
