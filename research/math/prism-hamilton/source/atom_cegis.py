"""Counterexample-guided exact robust atom composition.
Instead of enumerating all colored fragment signatures or 27^k child choices,
iteratively search a compatible response to a blocking-CNF adversary. A response
is checked by explicit edge color equality and path connectivity. Unsatisfiability
of the accumulated response-blocking CNF certifies robust composition.
"""
from itertools import combinations,permutations
from collections import Counter
from robust_cnf import decide
import time,json,sys

def match(P):
    if not P:yield ();return
    a,*r=P
    for j,b in enumerate(r):
        for m in match(r[:j]+r[j+1:]):yield ((a,b),)+m

def norm(P):return tuple(sorted(tuple(sorted(e)) for e in P))
ts=list(combinations(range(3),2))

def states(child,omit,distinct_only=False):
    out=[]
    for a in range(3):
        for b in range(3):
            if (child or distinct_only) and a==b:continue
            mi=(a,b+3);maj=sorted(set(range(6))-set(mi));flip=a>b
            sw=lambda x:(x+3)%6 if flip else x
            if child:
                t=ts.index(tuple(sorted((a,b))));canon=sorted(map(sw,maj));P=[(p,norm((sw(u),sw(v)) for u,v in m)) for p,m in enumerate(match(canon)) if p!=omit[t]]
            else:t=-1;P=[(-1,norm([tuple(x for x in maj if x<3),tuple(x for x in maj if x>=3)]))]
            for p,ma in P:
                for c in (0,1):
                    r=(mi,) if c else ma;b0=ma if c else (mi,);mask=sum(1<<x for e in r for x in e);code=tuple(((mask>>i)&1)|(((mask>>(i+3))&1)<<1) for i in range(3))
                    out.append((mask,code,r,b0,t,p))
    return out

def response(G,outer,children,outer_exit,q0,omitted,stats,distinct_only=False):
    n=1+max(max(e) for e in G);N=[[] for _ in range(n)]
    for a,b in G:N[a].append(b);N[b].append(a)
    for a in N:a.sort();assert len(a)==3
    ci={v:i for i,v in enumerate(children)};edge=[(u,N[u].index(v),v,N[v].index(u)) for u,v in G]
    mi=(outer_exit[0],outer_exit[1]+3);maj=sorted(set(range(6))-set(mi));qs=list(match(maj));qforbid=qs[q0]
    m=(1<<mi[0])|(1<<mi[1]);outercode=tuple(((m>>i)&1)|(((m>>(i+3))&1)<<1) for i in range(3))
    st=[states(v in ci,tuple(omitted.get(3*ci[v]+t,0) for t in range(3)) if v in ci else (),distinct_only) if v!=outer else [(m,outercode,(),(),-1,-1)] for v in range(n)]
    def check(D,complete=False):
        par=list(range(6*n))
        def root(x):
            while par[x]!=x:x=par[x]
            return x
        def union(x,y):
            a,b=root(x),root(y)
            if a==b:return False
            par[a]=b;return True
        for u,i,v,j in edge:
            for z in (0,1):assert union(6*u+i+3*z,6*v+j+3*z)
        for v,a in enumerate(D):
            if v==outer or len(a)!=1:continue
            s=st[v][a[0]]
            for u,w in s[2]+s[3]:
                if not union(6*v+u,6*v+w):return None
        # Any forbidden outer pair already connected fixes the majority matching permanently.
        if any(root(6*outer+u)==root(6*outer+w) for u,w in qforbid):return None
        if not complete:return True
        # Independent explicit path verification by composing local matchings and edge links.
        # No internal cycle; all components must contain exactly two outer ports.
        by={}
        for x in range(6*n):by.setdefault(root(x),[]).append(x)
        P=[]
        for comp in by.values():
            ends=sorted(x%6 for x in comp if x//6==outer)
            assert len(ends)==2
            if tuple(ends)!=mi:P.append(tuple(ends))
        q=qs.index(norm(P));assert q!=q0
        response=tuple((st[v][D[v][0]][4],st[v][D[v][0]][5]) for v in children)
        return q,response,[st[v][a[0]] for v,a in enumerate(D)]
    def rec(D):
        stats['search_nodes']+=1
        while True:
            changed=False
            for u,i,v,j in edge:
                U={st[u][k][1][i] for k in D[u]};V={st[v][k][1][j] for k in D[v]};W=U&V
                if not W:return None
                a=tuple(k for k in D[u] if st[u][k][1][i] in W);b=tuple(k for k in D[v] if st[v][k][1][j] in W)
                if a!=D[u]:D[u]=a;changed=True
                if b!=D[v]:D[v]=b;changed=True
            if not changed:break
        if check(D) is None:return None
        choices=[(len(a),v) for v,a in enumerate(D) if len(a)>1]
        if not choices:return check(D,True)
        _,v=min(choices)
        for j in D[v]:
            E=D.copy();E[v]=(j,);res=rec(E)
            if res is not None:return res
        return None
    return rec([tuple(range(len(s))) for s in st])

def robust(G,outer,children,stats):
    cert=[];m=len(children)
    for e in ts:
        for q0 in range(3):
            C=[];W=[]
            while True:
                sat,tree,clauses,S=decide(C,3*m);stats['cnf_nodes']+=S['nodes']
                if sat is None:
                    cert.append(dict(outer_exit=e,q0=q0,responses=W,clauses=clauses,unsat_tree=tree));break
                R=response(G,outer,children,e,q0,sat,stats)
                if R is None:return None,dict(outer_exit=e,q0=q0,adversary=sat,previous_responses=W)
                q,tp,local=R;cl=tuple((3*i+t,p) for i,(t,p) in enumerate(tp));assert cl not in C
                assert all(sat.get(v,0)!=p for v,p in cl)
                C.append(cl);W.append(dict(q=q,tp=tp,local=local));stats['responses']+=1
    return cert,None

def cube_orbits(k):
    orbits=[];seen=set()
    # Cube coordinate vertex labels 0..7, stabilizer of 0 is coordinate permutations.
    def perm(x,p):return sum(((x>>i)&1)<<p[i] for i in range(3))
    for s in combinations(range(1,8),k):
        if s in seen:continue
        orbit={tuple(sorted(perm(x,p) for x in s)) for p in permutations(range(3))};seen.update(orbit);orbits.append((s,len(orbit)))
    return orbits

if __name__=='__main__':
    atom=sys.argv[1] if len(sys.argv)>1 else 'K4';k=int(sys.argv[2]) if len(sys.argv)>2 else 3
    G=list(combinations(range(4),2)) if atom=='K4' else [(u,u^(1<<i)) for u in range(8) for i in range(3) if u<(u^(1<<i))]
    C=[(tuple(range(1,k+1)),1)] if atom=='K4' else cube_orbits(k)
    if len(sys.argv)>3 and sys.argv[3]!='all':C=[C[int(sys.argv[3])]]
    t=time.monotonic();rows=[]
    for child,norb in C:
        S=Counter();cert,bad=robust(G,0,child,S);print(atom,child,'orbit',norb,'PASS' if bad is None else 'FAIL',S,'elapsed',time.monotonic()-t,flush=True)
        rows.append(dict(atom=atom,edges=G,outer=0,children=child,orbit=norb,cert=cert,bad=bad))
    if len(sys.argv)>4:json.dump(rows,open(sys.argv[4],'w'))
