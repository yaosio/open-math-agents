"""Find balanced voltage-quotient flow maximizing compatible default
increment-register successor links. This is preference for a compact
symbolic core, not a claim that maximized links form connected cycle.
Exact expanded connectivity and word independently checked."""
import json,sys,time,itertools
from collections import Counter,defaultdict
from pysat.formula import WCNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.examples.rc2 import RC2
from dbflow_voltage_fast import qgraph_fast
from dbflow_voltage import full_components,voltage_gcd,paley

def solve(k,n,C,maxcuts=30):
    V,E=qgraph_fast(k,n,C);H=k**(n-1);M=len(E)
    lab=[[]for _ in range(H)];inc=[[]for _ in V];out=[{}for _ in V]
    for i,(a,b,l,z,r)in enumerate(E,1):lab[l].append(i);out[a][l]=i;inc[b].append(i)
    pool=IDPool(start_from=M+1);F=WCNF()
    for row in lab:F.extend(CardEnc.equals(row,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    for a,b in zip(inc,out):
        A=Counter(a);B=Counter(b.values());co=A&B;A-=co;B-=co
        aa=list(A.elements());bb=list(B.elements())
        if aa or bb:F.extend(CardEnc.equals(aa+[-x for x in bb],len(bb),vpool=pool,encoding=EncType.seqcounter).clauses)
    gates=[]
    for l in range(H):
        ds=[0]*n;v=l
        for j in range(n-1,-1,-1):ds[j]=v%k;v//=k
        # next label after increment of original head 0, normalized by next head.
        q=ds[1:]+[1];r=q[0];q=[(x-r)%k for x in q];ll=0
        for a in q:ll=k*ll+a
        g=pool.id();gates.append(g);F.append([g],weight=1)
        for i in lab[l]:
            a,b,l0,z,vol=E[i-1];j=out[b].get(ll)
            F.append([-g,-i]+([j]if j else []))
    st=time.perf_counter()
    with RC2(F,solver='g4',adapt=True,exhaust=True,trim=3)as S:
        for attempt in range(maxcuts):
            model=S.compute()
            if model is None:return None,'UNSAT',S.cost
            mod=set(model);chosen=[i-1 for i in range(1,M+1)if i in mod]
            parts,adj=full_components(k,V,E,chosen);print('maxsat',k,n,'cost',S.cost,'parts',len(parts),'time',round(time.perf_counter()-st,3),flush=True)
            if len(parts)==1:
                stack=[(0,None)];w=[]
                while stack:
                    v,z=stack[-1]
                    if adj[v]:u,c=adj[v].pop();stack.append((u,c))
                    else:
                        stack.pop()
                        if z is not None:w.append(z)
                w=w[::-1];ww=w+w[:n-1];assert len(w)==k**n and len({tuple(ww[i:i+n])for i in range(len(w))})==len(w)
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return {'word':w,'C':C,'deviations':S.cost,'chosen':[E[i]for i in chosen],'V':V},'SAT',S.cost
            for A in parts:
                if 0 in A:continue
                inside=set();outside=set()
                for i,(a,b,l,z,r)in enumerate(E,1):
                    for q in range(k):
                        if a*k+q in A:(inside if b*k+(q+r)%k in A else outside).add(i)
                for i in inside:S.add_clause([-i]+list(outside))
    return None,'CAP',None

if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);C=paley(k,n)if k%4==3 else [0]+[n//2 if i<=k//2 else n-n//2 for i in range(1,k)]
    w,r,c=solve(k,n,C);print('result',n,k,r,c,flush=True)
    if w:json.dump(w,open(f'dbflow-near-icr-{n}-{k}.json','w'))
