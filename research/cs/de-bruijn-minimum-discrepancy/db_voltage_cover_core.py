"""Solve only a small, translation-invariant union of ICR label orbits in
the lifted voltage graph. A connected expanded core can then attach
remaining full ICR orbits by fixed-reservoir successor swaps, not requiring
symmetry of the final word. Exact final complete-word verifier."""
import sys,time,json,random,itertools,heapq
import numpy as np
from collections import Counter,defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_voltage_fast import qgraph_fast
from dbflow_voltage import full_components
from db_reservoir_domains import domains

def solve(n,k,C,r,lo,layers,budget,maxcore):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);L=k**n;m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
    bad={i for i,a in enumerate(D)if not a} or {oid[0]}
    rel=[set()for q in O]
    for s in range(L):
        for a in range(k):rel[oid[s]].add(oid[a*m+s%m])
    core=set(bad)
    for _ in range(layers):core|=set.union(*(rel[i]for i in core))
    Q={s for i in core for s in O[i]};labs={s for s in Q if s<m}
    assert len(Q)==k*len(labs)
    V,E=qgraph_fast(k,n,C)
    # Nonnegative constant-reservoir restriction, for z = H_start -
    # histogram(label). Source potential is just before the last output
    # of the known n-letter label, so subtract shifted history and last output.
    old=len(E)
    def buffer_ok(e):
        a,b,l,z,_=e;Y,h=V[a];hc=Counter(h)
        return all(Y[(j-1)%k]-Y[j]+C[1]-hc[(j-1)%k]-(j==z)>=0 for j in range(k))
    E=[e for e in E if e[2]in labs and buffer_ok(e)]
    print('reservoir-compatible candidate arcs',old,'->',len(E),flush=True)
    # Only root SCC can participate in a connected solution.
    out=[[]for _ in V];inc=[[]for _ in V]
    for i,(a,b,l,z,r0)in enumerate(E):out[a].append(i);inc[b].append(i)
    def reach(rs,idx):
        P={0};q=[0]
        for a in q:
            for i in rs[a]:
                b=E[i][idx]
                if b not in P:P.add(b);q.append(b)
        return P
    good=reach(out,1)&reach(inc,0)
    E=[e for e in E if e[0]in good and e[1]in good]
    M=len(E);lab={l:[]for l in labs};out=[[]for _ in V];inc=[[]for _ in V]
    for i,(a,b,l,z,v)in enumerate(E,1):out[a].append(i);inc[b].append(i);lab[l].append(i)
    print('voltage core',n,k,'orbits',len(core),'of',len(O),'labels',len(labs),'V/E',len(good),len(E),flush=True)
    if any(not lab[l] and oid[l] in bad for l in lab):print('missing required label',flush=True);return None
    pool=IDPool(start_from=M+1);cl=[]
    gates={i:pool.id()for i in core}
    for i in bad:cl.append([gates[i]])
    for l,x in lab.items():
        g=gates[oid[l]]
        cl+=CardEnc.atmost(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
        cl.append([-g]+x)
        for p in x:cl.append([-p,g])
    if maxcore<len(gates):cl+=CardEnc.atmost(list(gates.values()),maxcore,vpool=pool,encoding=EncType.seqcounter).clauses
    # All pure-zero output steps, anchored at quotient root.
    paths=[]
    def back(v,shift,depth,path):
        if depth==0:
            if (V[v][1][-1]+shift)%k!=0:paths.append(path)
            return
        for i in inc[v]:
            a,b,l,z,r0=E[i-1];q=(shift-r0)%k
            if (z+q)%k==0:back(a,q,depth-1,[i]+path)
    for i in lab[0]:
        if E[i-1][0]==0:back(0,0,n-1,[i])
    opts=[]
    for path in paths:
        G={oid[E[i-1][2]]for i in path}|bad
        if len(G)>maxcore:continue
        p=pool.id();opts.append(p)
        for i in path:cl.append([-p,i])
        for g in G:cl.append([-p,gates[g]])
    if not opts:print('no pure path within core cap',flush=True);return None
    cl+=CardEnc.equals(opts,1,vpool=pool,encoding=EncType.seqcounter).clauses
    print('pure path choices',len(opts),'of',len(paths),flush=True)
    print('optional core size <=',maxcore,'cnf orig',len(cl),flush=True)
    for a,b in zip(inc,out):
        A=Counter(a);B0=Counter(b);c=A&B0;A-=c;B0-=c;aa=list(A.elements());bb=list(B0.elements())
        if aa or bb:cl+=CardEnc.equals(aa+[-j for j in bb],len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};D=[set(a)for a in D]
    shift={}
    for i,z in enumerate(B):
        for a in range(k):
            for c in range(k):
                t=list(z);t[a]+=1;t[c]-=1
                if t[c]>=0:shift[i,a,c]=ix[tuple(t)]
    # Every attached constant-buffer orbit must be in a component
    # reached by one of the core's unused default edges. Relax "unused
    # default" to any selected core label placement, yielding necessary
    # component-coverage clauses independent of exact attachment order.
    states={(o,d):i for i,(o,d)in enumerate((o,d)for o in range(len(O))for d in D[o])}
    par=list(range(len(states)))
    def root(i):
        while i!=par[i]:par[i]=par[par[i]];i=par[i]
        return i
    def joins(a,b):
        a=root(a);b=root(b);par[a]=b
    def contacts(s,d):
        a=(s//m+1)%k
        for b in range(k):
            if a==b:continue
            v=((b-1)%k)*m+s%m;j=oid[v];z=shift.get((d,a,b))
            if z in D[j]:yield j,z
    for (o,d),i in states.items():
        for s in O[o]:
            for j,z in contacts(s,d):
                if j!=o:joins(i,states[j,z])
    comps={o:{root(states[o,d])for d in D[o]}for o in range(len(O))}
    touch=defaultdict(list)
    for i,(a,b,l,z,rr)in enumerate(E,1):
        Y,h=V[a];hc=Counter(h)
        zz=tuple(Y[(j-1)%k]-Y[j]+C[1]-hc[(j-1)%k]-(j==z)for j in range(k))
        assert zz in ix
        cs=set()
        # Translate the entire label and its reservoir.
        letters=tuple(h)+(z,)
        for q in range(k):
            s0=sum(((c+q)%k)*k**(n-1-j)for j,c in enumerate(letters))
            d0=ix[tuple(zz[(j-q)%k]for j in range(k))]
            for j,d in contacts(s0,d0):
                if j!=oid[s0]:cs.add(root(states[j,d]))
        for c in cs:touch[c].append(i)
    tv={c:pool.id()for c in touch}
    for c,row in touch.items():cl.append([-tv[c]]+row)
    for o,cs in comps.items():
        row=([gates[o]]if o in gates else [])+[tv[c]for c in cs if c in tv]
        if not row:print('component cover impossible',o,flush=True);return None
        cl.append(row)
    print('component cover',len(set(root(i)for i in par)),'components',len(tv),'reachable',len(O),'orbit clauses',flush=True)
    lo=[0]+list(lo)+[r-a for a in lo[::-1]]+[r]
    assert len(lo)==k+1
    H0=[n+lo[1]]+[lo[j]-lo[j-1]for j in range(1,k)]
    st=time.perf_counter();rng=random.Random(57);best=0;cuts=0
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        for it in range(200):
            left=budget-S.accum_stats()['conflicts']
            if left<=0:break
            S.conf_budget(left);ok=S.solve_limited()
            if ok is not True:print('result',ok,'conflicts',S.accum_stats()['conflicts'],'sec',time.perf_counter()-st,flush=True);break
            model=set(S.get_model());ids=[i-1 for i in range(1,M+1)if i in model]
            chosen_core={i for i,g in gates.items()if g in model};Q={s for i in chosen_core for s in O[i]}
            parts,adj=full_components(k,V,E,ids)
            if len(parts)>1:
                for A in parts:
                    if 0 in A:continue
                    inside=set();outside=set()
                    for i,(a,b,l,z,v)in enumerate(E,1):
                        for q in range(k):
                            if a*k+q in A:(inside if b*k+(q+v)%k in A else outside).add(i)
                    for i in inside:S.add_clause([-i]+list(outside))
                    cuts+=1
                continue
            stack=[(0,None)];w=[]
            while stack:
                v,z=stack[-1]
                if adj[v]:u,c=adj[v].pop();stack.append((u,c))
                else:
                    stack.pop()
                    if z is not None:w.append(z)
            w=w[::-1];N=len(w);assert N==len(Q)
            ww=w+w[:n-1];p0=next(i for i in range(N)if ww[i:i+n]==[0]*n);w=w[p0:]+w[:p0];ww=w+w[:n]
            code=lambda a:sum(c*k**(n-1-j)for j,c in enumerate(a))
            ss=[code(ww[j:j+n])for j in range(N)]
            assert set(ss)==Q and len(set(ss))==N
            pp={s:t for s,t in zip(ss,ss[1:]+ss[:1])};dep={};H=H0[:]
            for i,s in enumerate(ss):
                h=Counter(ww[i:i+n]);z=tuple(H[a]-h[a]for a in range(k))
                assert z in ix,(s,z)
                for j in range(1,k):
                    for a in range(k):
                        q=sum(H[(a+c)%k]for c in range(j));assert lo[j]<=q<=lo[j]+n,(q,j,lo)
                dep[s]=ix[z];a=w[i];H[a]-=1;H[(a+1)%k]+=1
            assert H==H0
            json.dump({'word':w,'core_orbits':sorted(chosen_core),'C':C,'r':r,'lo':lo,'buffers':{s:B[i]for s,i in dep.items()},'next':pp},open(f'dbvoltage-cover-core-{n}-{k}-{maxcore}-{it}.json','w'))
            for tr in range(8):
                pp2=dict(pp);d=dict(dep);grown=set(chosen_core);heap=[]
                def push(u):
                    if pp2[u]!=F(u):return
                    a=(u//m+1)%k
                    for b in range(k):
                        if b==a:continue
                        v=((b-1)%k)*m+u%m;o=oid[v]
                        if o in grown:continue
                        dn=shift.get((d[u],a,b))
                        if dn in D[o]:heapq.heappush(heap,(len(D[o]),rng.random(),u,v,o,dn))
                for u in Q:push(u)
                while heap:
                    _,_,u,v,o,dn=heapq.heappop(heap)
                    if o in grown or pp2[u]!=F(u):continue
                    grown.add(o)
                    for s in O[o]:pp2[s]=F(s);d[s]=dn
                    pp2[u],pp2[v]=pp2[v],pp2[u]
                    for s in O[o]:push(s)
                if len(grown)>best:best=len(grown);print('attach',it,tr,'best',best,'of',len(O),flush=True)
                if len(grown)==len(O):
                    s=0;word=[];visited=set()
                    for _ in range(L):assert s not in visited;visited.add(s);word.append(s//m);s=pp2[s]
                    assert s==0 and len(visited)==L
                    for a,b in itertools.combinations(range(k),2):
                        x=l=h=0
                        for c in word:x+=(c==a)-(c==b);l=min(l,x);h=max(h,x)
                        assert h-l<=n
                    json.dump({'word':word,'core_word':w,'C':C,'r':r,'lo':lo},open(f'dbvoltage-covercore-{n}-{k}.json','w'))
                    print('FOUND',n,k,'time',time.perf_counter()-st,'conflicts',S.accum_stats()['conflicts'],flush=True);return word
            S.add_clause([-i-1 for i in ids])
            if time.perf_counter()-st>120:break
    print('finished best',best,'of',len(O),'cuts',cuts,flush=True)
if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);C=list(map(int,sys.argv[4].split(',')));lo=list(map(int,sys.argv[5].split(',')))
    for lay in map(int,sys.argv[6:]):
        if solve(n,k,C,r,lo,2,60000,lay):break
