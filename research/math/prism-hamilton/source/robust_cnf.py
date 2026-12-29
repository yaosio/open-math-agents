"""Symbolic exact robust-composition test, no Cartesian product of all child omissions.
Clauses: to block response (q,t_i,p_i), at least one child must omit p_i at t_i.
Each child/exit variable has domain {0,1,2}; all clauses positive equality disjunctions.
Unsat certificate is a ternary variable decision tree with a falsified-clause leaf.
"""
import json,sys,time
from collections import Counter

def decide(clauses,nvars,domain=3):
    # clauses list of literal tuples (variable,value), unique variables within each clause.
    C=list(dict.fromkeys(tuple(sorted(set(c))) for c in clauses));C.sort(key=len)
    # Remove redundant supersets from the blocking CNF (smaller clause is stronger).
    selected=[]
    for i,c in enumerate(C):
        sc=set(c)
        if not any(s<=sc for _,s in selected):selected.append((i,sc))
    C0=[(i,c) for i,c in enumerate(C)]
    stats=Counter();A={}
    def search(cur):
        stats['nodes']+=1
        rest=[]
        for i,c in cur:
            if any(A.get(v)==p for v,p in c):continue
            d=tuple((v,p) for v,p in c if v not in A)
            if not d:return ('leaf',i),None
            rest.append((i,d))
        if not rest:return None,dict(A)
        unit=next(((i,c[0]) for i,c in rest if len(c)==1),None)
        if unit:
            i,(v,p)=unit;tree=[];stats['units']+=1
            for x in range(domain):
                if x!=p:tree.append(('leaf',i));continue
                A[v]=x;a,b=search(rest);del A[v]
                if b is not None:return None,b
                tree.append(a)
            return ('branch',v,tree),None
        # Prefer a variable in a shortest clause with many other occurrences.
        best=min(rest,key=lambda x:len(x[1]))[1];occ=Counter(v for _,c in rest for v,_ in c)
        v=max((v for v,p in best),key=lambda v:occ[v]);tree=[]
        for x in range(domain):
            A[v]=x;a,b=search(rest);del A[v]
            if b is not None:return None,b
            tree.append(a)
        return ('branch',v,tree),None
    tree,sat=search([(i,tuple(sorted(s))) for i,s in selected])
    # Independent verification from original (not simplified) clauses.
    if sat is not None:
        assert all(any(sat.get(v,0)==p for v,p in c) for c in C)
    else:
        def verify(t,a):
            if t[0]=='leaf':return all(v in a and a[v]!=p for v,p in C0[t[1]][1])
            v=t[1];return v not in a and v<nvars and len(t[2])==domain and all(verify(b,a|{v:x}) for x,b in enumerate(t[2]))
        assert verify(tree,{})
    return sat,tree,C,stats

def check_rows(rows):
    S=Counter();cert=[]
    for a in rows:
        j=a['children']
        for row in a['rows']:
            for q0 in range(3):
                C=[[(3*i+t,p) for i,(t,p) in enumerate(r['tp'])] for r in row['responses'] if r['q']!=q0]
                sat,tree,clauses,stats=decide(C,3*j);assert sat is None,(a,row,q0,sat)
                S.update(stats);S['tests']+=1
                cert.append(dict(children=j,outer_exit=row['outer_exit'],q0=q0,clauses=clauses,tree=tree))
    return S,cert
if __name__=='__main__':
    path=sys.argv[1] if len(sys.argv)>1 else 'prism-hamilton/notes/three-four-cap-robust-certificate.json';st=time.monotonic()
    S,cert=check_rows(json.load(open(path)));print('CNF exact robustness',S,'elapsed',time.monotonic()-st)
    if len(sys.argv)>2:json.dump(cert,open(sys.argv[2],'w'))
