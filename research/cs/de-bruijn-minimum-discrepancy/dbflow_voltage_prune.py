"""Exact Hall support on quotient histories, F2 edge-flow implications,
and voltage-based component cuts. One quotient label per normalized word."""
import itertools,sys,time,json,math
from collections import defaultdict,Counter
from dbflow_voltage import *
from dbflow_voltage_fast import qgraph_fast
from dbflow_hall import support
from dbflow_parity import parity

def pruneQ(V,E,k,n):
    M=len(E);L=k**(n-1);H=k**(n-2)
    byh=defaultdict(list);inc=[[]for _ in V];out=[[]for _ in V];lab=[[]for _ in range(L)]
    for i,v in enumerate(V):byh[v[1]].append(i)
    for i,(a,b,l,z,r)in enumerate(E):inc[b].append(i);out[a].append(i);lab[l].append(i)
    live=bytearray([1])*M;rounds=0
    while True:
        rounds+=1;rem=set()
        if any(not any(live[x]for x in ls)for ls in lab):return None,'missing',rounds
        for h,nodes in byh.items():
            rows=[0]*k;data=[]
            for v in nodes:
                A=B=0
                for i in inc[v]:
                    if live[i]:A|=1<<(E[i][2]//H)
                for i in out[v]:
                    if live[i]:B|=1<<(E[i][2]%k)
                data.append((v,A,B));x=A
                while x:b=x&-x;x^=b;rows[b.bit_length()-1]|=B
            sup=support(rows,k)
            if sup is None:return None,'Hall',rounds
            for v,A,B in data:
                for i in inc[v]:
                    if live[i]and not(sup[E[i][2]//H]&B):rem.add(i)
                q=0;x=A
                while x:b=x&-x;x^=b;q|=sup[b.bit_length()-1]
                for i in out[v]:
                    if live[i]and not(q>>(E[i][2]%k)&1):rem.add(i)
        for i in rem:live[i]=0
        def reach(adj,d):
            q=[0];s={0}
            for v in q:
                for i in adj[v]:
                    if live[i]:
                        u=E[i][d]
                        if u not in s:s.add(u);q.append(u)
            return s
        both=reach(out,1)&reach(inc,0)
        for i,(a,b,l,z,r)in enumerate(E):
            if live[i]and(a not in both or b not in both):live[i]=0;rem.add(i)
        if not rem:break
    ids={v:i for i,v in enumerate(sorted(both))}
    return ([V[v]for v in sorted(both)],[(ids[a],ids[b],l,z,r)for i,(a,b,l,z,r)in enumerate(E)if live[i]]),'ok',rounds

def prepQ(V,E,k,n):
    old=len(E)
    while True:
        pr,r,_=pruneQ(V,E,k,n)
        if pr is None:return None,r
        V,E=pr;pe,r,_=parity(V,[e[:4]for e in E],k,n-1)
        if pe is None:return None,r
        forced,groups=pe;false={a for a,b in forced if not b};true={a for a,b in forced if b}
        cls={i:(i,False)for i in range(len(E))}
        for i,j,s in groups:cls[i]=(j,s)
        lab=defaultdict(list)
        for i,e in enumerate(E):lab[e[2]].append(i)
        for xs in lab.values():
            buckets=defaultdict(list);pol=defaultdict(set)
            for i in xs:r,s=cls[i];buckets[(r,s)].append(i);pol[r].add(s)
            for bs in buckets.values():
                if len(bs)>1:false.update(bs)
            both=[r for r,v in pol.items()if len(v)==2]
            if len(both)>1:return None,'multiple-complement'
            if both:false.update(i for i in xs if cls[i][0]!=both[0])
            tt=[i for i in xs if i in true]
            if len(tt)>1:return None,'multiple-true'
            if tt:false.update(i for i in xs if i!=tt[0])
        facts={}
        for i,v in itertools.chain(((i,False)for i in false),((i,True)for i in true)):
            r,s=cls[i];v^=s
            if r in facts and facts[r]!=v:return None,'parity-conflict'
            facts[r]=v
        for i,(r,s)in cls.items():
            if r in facts:
                if facts[r]^s:true.add(i)
                else:false.add(i)
        if true&false:return None,'conflict'
        if not false:return (V,E,cls,true,old),'ok'
        E=[e for i,e in enumerate(E)if i not in false]

def solveQ(k,n,C,budget=100000,solver='cadical195'):
    V,E=qgraph_fast(k,n,C)
    if V is None:return None,'graphcap',[]
    D,r=prepQ(V,E,k,n)
    if D is None:return None,r,[]
    V,E,cls,true,old=D
    reps={r for r,s in cls.values()};idx={r:i+1 for i,r in enumerate(sorted(reps))}
    expr=[-idx[r]if s else idx[r]for r,s in cls.values()]
    H=k**(n-1);M=len(E);lab=[[]for _ in range(H)];inc=[[]for _ in V];out=[[]for _ in V]
    pool=IDPool(start_from=len(idx)+1);cla=[];native=[];use_native=solver in ['minicard','gluecard4']
    def equals(ls,b):
        if use_native:native.extend([(ls,b),([-x for x in ls],len(ls)-b)])
        else:cla.extend(CardEnc.equals(ls,b,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i,(a,b,l,z,r)in enumerate(E):lab[l].append(expr[i]);inc[b].append(expr[i]);out[a].append(expr[i])
    for i in true:cla.append([expr[i]])
    for x in lab:equals(x,1)
    for a,b in zip(inc,out):
        A=Counter(a);B=Counter(b);co=A&B;A-=co;B-=co
        aa=list(A.elements());bb=list(B.elements())
        if aa or bb:equals(aa+[-x for x in bb],len(bb))
    stats=[len(V),old,M,len(idx),H,len(cla)+len(native)];cuts=0
    with Solver(name=solver,bootstrap_with=cla)as S:
        for x,b in native:S.add_atmost(x,b)
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);r=S.solve_limited()
            if r is not True:return None,'UNSAT'if r is False else 'CAP',stats+[cuts,S.accum_stats()['conflicts']]
            mod=set(S.get_model());chosen=[i for i,x in enumerate(expr)if x in mod]
            assert len(chosen)==H
            comp,g,t=voltage_gcd(k,V,E,chosen)
            if comp==1 and g==1:
                parts,adj=full_components(k,V,E,chosen);assert len(parts)==1
                stack=[(0,None)];w=[]
                while stack:
                    a,z=stack[-1]
                    if adj[a]:v,c=adj[a].pop();stack.append((v,c))
                    else:
                        stack.pop()
                        if z is not None:w.append(z)
                w=w[::-1];ww=w+w[:n-1];assert len(w)==k**n and len({tuple(ww[i:i+n])for i in range(len(w))})==len(w)
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return w,'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            if comp==1:
                # The expanded root component (r=t[v]-t[0] mod g)
                # omits other necessary pure-root vertices if g>1.
                # A connected selected flow MUST add an edge crossing it.
                outcut=[]
                for i,(a,b,l,z,r)in enumerate(E):
                    if a not in t or b not in t:continue
                    if (t[a]+r-t[b])%g:outcut.append(expr[i])
                # Include edges leaving the currently active quotient vertex set:
                # a new solution may route through formerly unused vertices.
                for i,(a,b,l,z,r)in enumerate(E):
                    if a in t and b not in t:outcut.append(expr[i])
                S.add_clause(list(set(outcut)));cuts+=1
            else:
                # quotient components; use full components as conservative fallback
                parts,_=full_components(k,V,E,chosen);dedup=set()
                for A in parts:
                    if 0 in A:continue
                    inside=set();outgoing=set()
                    for i,(a,b,l,z,r)in enumerate(E):
                        for q in range(k):
                            if a*k+q in A:(inside if b*k+(q+r)%k in A else outgoing).add(expr[i])
                    y=tuple(sorted(outgoing))
                    for x in inside:
                        row=tuple(sorted(set(y+(-x,))))
                        if row not in dedup:S.add_clause(list(row));dedup.add(row)
                    cuts+=1
    return None,'CAP',stats+[cuts,budget]

if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);solver=sys.argv[4]if len(sys.argv)>4 else 'cadical195'
    C=paley(k,n)if k%4==3 else [0]+[n//2 if a<=k//2 else n-n//2 for a in range(1,k)]
    t=time.perf_counter();w,r,stats=solveQ(k,n,C,budget,solver)
    print(n,k,solver,r,stats,'seconds',round(time.perf_counter()-t,3),flush=True)
    if w:json.dump({'C':C,'word':w},open(f'dbflow-voltage-pruned-{n}-{k}-{solver}.json','w'))
