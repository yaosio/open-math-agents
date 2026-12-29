"""Independent verification of interval cover, with constructive forced-packing certificate for each interval.
The mathematical interval theorem then covers every binary placement and every admissible child set.
"""
import json,sys,time,random
from collections import Counter
from atom_interval_cover import interval
from forced_circuit_packing import solve_fixed
from verify_forced_packing import concrete
from graphlib import TopologicalSorter
from itertools import combinations

def extract(G,outer,local):
    n=1+max(max(e) for e in G);N=[[] for _ in range(n)]
    for u,v in G:N[u].append(v);N[v].append(u)
    for a in N:a.sort()
    A=[[] for _ in range(n)]
    for u,v in G:
        a=N[u].index(v);b=N[v].index(u);M=local[u][0];Q=local[v][0]
        assert (M>>a&1)==(Q>>b&1) and (M>>(a+3)&1)==(Q>>(b+3)&1)
        if (M>>a&1)!=(M>>(a+3)&1):A[u].append(v);A[v].append(u)
    assert all(len(a) in (0,2) for a in A);S=set();C=[]
    for u in range(n):
        if not A[u] or u in S:continue
        c=[u];S.add(u);prev=-1;v=u
        while True:
            w=next(x for x in A[v] if x!=prev)
            if w==u:break
            assert w not in S;S.add(w);c.append(w);prev,v=v,w
        assert len(c)%2==0;C.append(tuple(c))
    return tuple(C),S

def check(file):
    row=json.load(open(file)) if isinstance(file,str) else file;assert row['bad'] is None;G=row['edges'];outer=row['outer'];n=1+max(max(e) for e in G);V=set(range(n))-{outer};idx={v:j for j,v in enumerate(sorted(V))};stats=Counter();rng=random.Random(503);proof=[]
    assert {(tuple(r['outer_exit']),r['q0']) for r in row['cert']}=={(e,q) for e in combinations(range(3),2) for q in range(3)}
    for R in row['cert']:
        e=tuple(R['outer_exit']);q=R['q0'];clauses=set();witness=[]
        for W in R['responses']:
            local=W['local'];L,U=interval(local,outer);assert L==set(W['lower']) and U==set(W['upper']) and L<=set(W['children'])<=U
            C,S=extract(G,outer,local);assert S==U|{outer};s=solve_fixed(G,C,outer,L,e,q,stats)
            assert s is not None,(file,e,q,L,U)
            # Independently construct against random real choices at L, U, and an intermediate placement.
            for Child in [sorted(L),sorted(U),sorted(L|{v for v in U-L if rng.randrange(2)})]:
                # Recompute compact packing at enlarged set, exercising exact monotonicity theorem.
                x=solve_fixed(G,C,outer,Child,e,q,stats);assert x is not None
                concrete(G,outer,Child,e,q,x,[[rng.randrange(3) for j in range(3)] for v in Child]);stats['constructed']+=1
            clauses.add(tuple(sorted([(idx[v],0) for v in L]+[(idx[v],1) for v in V-U])))
            witness.append(dict(lower=sorted(L),upper=sorted(U),packing=s));stats['intervals']+=1
        CC=[tuple(map(tuple,c)) for c in R['clauses']];assert set(CC)==clauses
        def verify(t,a):
            stats['proof_nodes']+=1
            if t[0]=='leaf':assert all(v in a and a[v]!=p for v,p in CC[t[1]])
            else:
                v=t[1];assert v not in a and 0<=v<len(V) and len(t[2])==2
                for p,b in enumerate(t[2]):verify(b,a|{v:p})
        verify(R['unsat_tree'],{})
        proof.append(dict(outer_exit=e,q0=q,witnesses=witness,clauses=CC,unsat_tree=R['unsat_tree']))
    return stats,dict(atom=row['atom'],edges=G,outer=outer,cert=proof)
if __name__=='__main__':
    t=time.monotonic()
    for f in sys.argv[1:]:
        S,p=check(f);print(f,S,'elapsed',time.monotonic()-t,flush=True);json.dump(p,open(f.replace('intervals.json','intervals-compact.json'),'w'))
