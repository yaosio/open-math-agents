"""Additional quotient by multiplicative automorphisms preserving C.
Translation-normalized graph has voltage labels. Multiplying alphabet by
unit u sends voltages to u*r. Each edge orbit covers a label orbit once;
discard edge orbits with larger stabilizer multiplicity. Exact balance at
representatives and expanded connectivity/word verification."""
import sys,time,math,itertools,json
from collections import Counter,defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from dbflow_voltage import qgraph,full_components,voltage_gcd,paley
from dbflow_voltage_fast import qgraph_fast
from dbflow_symmetry import orbitmap

def solve(k,n,C,u,budget=80000):
    assert math.gcd(k,u)==1 and all(C[(a*u)%k]==C[a]for a in range(k))
    V,E=qgraph_fast(k,n,C)
    if V is None:return None,'graphcap',[]
    H=k**(n-1);ix={v:i for i,v in enumerate(V)};J=pow(u,-1,k)
    def multlab(l):
        d=[]
        for _ in range(n):d.append(l%k);l//=k
        z=0
        for a in reversed(d):z=z*k+(a*u)%k
        return z
    pv=[ix[(tuple(Y[(a*J)%k]for a in range(k)),tuple((a*u)%k for a in h))]for Y,h in V]
    ei={e:i for i,e in enumerate(E)}
    pe=[ei[(pv[a],pv[b],multlab(l),z*u%k,r*u%k)]for a,b,l,z,r in E]
    vo,VO=orbitmap(pv);eo,EO=orbitmap(pe);lo,LO=orbitmap([multlab(l)for l in range(H)])
    # Only exact-once label orbit embeddings: edge orbit and label orbit
    # must have equal sizes. Preserve all necessary edge choices under symmetry.
    valid=[o for o in EO if len(o)==len(LO[lo[E[o[0]][2]]])]
    M=len(valid);ids={e:i+1 for i,o in enumerate(valid)for e in o}
    lab=[[]for _ in range(H)];inc=[[]for _ in V];out=[[]for _ in V]
    for i,(a,b,l,z,r)in enumerate(E):
        if i not in ids:continue
        x=ids[i];inc[b].append(x);out[a].append(x);lab[l].append(x)
    pool=IDPool(start_from=M+1);Cnf=[]
    for o in LO:
        row=lab[o[0]]
        if not row:return None,'missing label orbit',[len(V),len(E),len(VO),len(EO),len(LO),M]
        Cnf+=CardEnc.equals(row,1,vpool=pool,encoding=EncType.seqcounter).clauses
    for o in VO:
        a=Counter(inc[o[0]]);b=Counter(out[o[0]]);co=a&b;a-=co;b-=co
        aa=list(a.elements());bb=list(b.elements())
        if aa or bb:Cnf+=CardEnc.equals(aa+[-x for x in bb],len(bb),vpool=pool,encoding=EncType.seqcounter).clauses
    cuts=0;stats=[len(V),len(E),len(VO),len(EO),len(LO),M,len(Cnf)]
    with Solver(name='cadical195',bootstrap_with=Cnf)as S:
        while S.accum_stats()['conflicts']<budget:
            S.conf_budget(budget-S.accum_stats()['conflicts']);r=S.solve_limited()
            if r is not True:return None,'UNSAT'if r is False else 'CAP',stats+[cuts,S.accum_stats()['conflicts']]
            mod=set(S.get_model());chosen=[i for x,o in enumerate(valid,1)if x in mod for i in o]
            assert len(chosen)==H and len({E[i][2]for i in chosen})==H
            comp,g,t=voltage_gcd(k,V,E,chosen);parts,adj=full_components(k,V,E,chosen)
            assert (comp==1 and g==1)==(len(parts)==1)
            if len(parts)==1:
                stack=[(0,None)];word=[]
                while stack:
                    v,z=stack[-1]
                    if adj[v]:a,c=adj[v].pop();stack.append((a,c))
                    else:
                        stack.pop()
                        if z is not None:word.append(z)
                w=word[::-1];ww=w+w[:n-1]
                assert len(w)==k**n and len({tuple(ww[i:i+n])for i in range(len(w))})==len(w)
                for a,b in itertools.combinations(range(k),2):
                    x=lo=hi=0
                    for c in w:x+=(c==a)-(c==b);lo=min(lo,x);hi=max(hi,x)
                    assert x==0 and hi-lo<=n
                return w,'SAT',stats+[cuts,S.accum_stats()['conflicts']]
            for A in parts:
                if 0 in A:continue
                internal=set();outgoing=set()
                for i,(a,b,l,z,r)in enumerate(E):
                    if i not in ids:continue
                    for q in range(k):
                        if a*k+q in A:
                            (internal if b*k+(q+r)%k in A else outgoing).add(ids[i])
                for i in internal:S.add_clause([-i]+list(outgoing))
                cuts+=1
    return None,'CAP',stats+[cuts,budget]
def order(k,u):
    a=u;r=1
    while a!=1:a=a*u%k;r+=1
    return r
if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);C=paley(k,n)if k%4==3 else [0]+[n//2 if a<=k//2 else n-n//2 for a in range(1,k)]
    us=[u for u in range(2,k)if math.gcd(u,k)==1 and all(C[a]==C[a*u%k]for a in range(k))]
    us.sort(key=lambda u:-order(k,u))
    t=time.perf_counter();seen=set()
    for u in us:
        group=frozenset(pow(u,i,k)for i in range(order(k,u)))
        if group in seen:continue
        seen.add(group);w,r,stats=solve(k,n,C,u,budget)
        print(n,k,'multiplier',u,'action order',len(group),r,stats,'time',round(time.perf_counter()-t,3),flush=True)
        if w:json.dump({'C':C,'u':u,'word':w},open(f'dbflow-multiplier-{n}-{k}.json','w'));break
