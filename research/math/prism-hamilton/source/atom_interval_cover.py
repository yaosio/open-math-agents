"""Exact all-placement robustness via intervals from a single unrestricted response.
For each outer exit & forbidden q0 find an uncovered child placement, produce one
open path-cover response with all child options allowed, and certify the interval
[nonordinary local-state support, distinct-exit vertices] by forced-circuit theorem.
Binary blocking CNF refutes any uncovered placement, no 2^(n-1) enumeration.
"""
from atom_cegis import response,ts
from robust_cnf import decide
from itertools import combinations
from collections import Counter
import time,sys,json,subprocess

def interval(local,outer):
    lower=set();upper=set()
    for v,s in enumerate(local):
        if v==outer:continue
        r,b=s[2],s[3];mi,ma=(r,b) if len(r)==1 else (b,r)
        a,c=mi[0];assert a<3<=c
        if a!=c-3:upper.add(v)
        if not all((u<3)==(w<3) for u,w in ma):lower.add(v)
    assert lower<=upper
    return lower,upper

def all_placements(G,outer,stats,deadline=None):
    n=1+max(max(e) for e in G);V=list(range(n));V.remove(outer);idx={v:i for i,v in enumerate(V)};cert=[]
    for e in ts:
        for q0 in range(3):
            C=[];W=[]
            while True:
                if deadline is not None and time.monotonic()>deadline:return None,dict(timeout=True,outer_exit=e,q0=q0,partial=cert,responses=W)
                sat,tree,clauses,St=decide(C,len(V),domain=2);stats['cnf_nodes']+=St['nodes']
                if sat is None:cert.append(dict(outer_exit=e,q0=q0,responses=W,clauses=clauses,unsat_tree=tree));break
                children=[v for v in V if sat.get(idx[v],0)];om={3*j+t:-1 for j in range(len(children)) for t in range(3)}
                R=response(G,outer,children,e,q0,om,stats)
                if R is None:return None,dict(outer_exit=e,q0=q0,placement=children,partial=cert,responses=W)
                q,tp,local=R;L,U=interval(local,outer);assert L<=set(children)<=U
                cl=tuple(sorted([(idx[v],0) for v in L]+[(idx[v],1) for v in V if v not in U]));assert cl not in C
                assert all(sat.get(v,0)!=p for v,p in cl)
                C.append(cl);W.append(dict(q=q,children=children,lower=sorted(L),upper=sorted(U),local=local));stats['intervals']+=1
    return cert,None

if __name__=='__main__':
    atom=sys.argv[1] if len(sys.argv)>1 else 'cube'
    if atom=='K4':G=list(combinations(range(4),2))
    elif atom=='cube':G=[(u,u^(1<<i)) for u in range(8) for i in range(3) if u<(u^(1<<i))]
    elif atom=='dodecahedron':
        line=subprocess.check_output(['/tmp/plantri58','-d','-a','-m5','12'],stderr=subprocess.DEVNULL).strip();_,t=line.split(b' ',1);G=[(u,v-97) for u,s in enumerate(t.split(b',')) for v in s if u<v-97]
    else:G=json.load(open(atom))
    t=time.monotonic();S=Counter();r,b=all_placements(G,0,S,t+60);print(atom,'PASS' if b is None else 'FAIL',S,'sec',time.monotonic()-t,'bad',None if b is None else {k:v for k,v in b.items() if k not in ['partial','responses']},flush=True)
    if len(sys.argv)>2:json.dump(dict(atom=atom,edges=G,outer=0,cert=r,bad=b),open(sys.argv[2],'w'))
