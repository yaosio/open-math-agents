"""Independent certificate verifier for robust atom responses and ternary UNSAT trees.
No dependency on search algorithm, propagation, or determinant solver.
"""
import json,glob,sys,time
from itertools import combinations,permutations
from collections import Counter

def perms4(P):
    assert len(P)==4
    a,b,c,d=sorted(P);return [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]

def norm(P):return tuple(sorted(tuple(sorted(e)) for e in P))

def verify(row):
    G=row['edges'];outer=row['outer'];children=row['children'];n=1+max(max(e) for e in G);N=[[] for _ in range(n)]
    for a,b in G:N[a].append(b);N[b].append(a)
    for a in N:a.sort();assert len(a)==3
    ts=list(combinations(range(3),2));required={(t,q) for t in ts for q in range(3)};assert row['bad'] is None and len(row['cert'])==9;seen=set();S=Counter()
    for R in row['cert']:
        e=tuple(R['outer_exit']);q0=R['q0'];seen.add((e,q0));mi=(e[0],e[1]+3);qs=perms4(set(range(6))-set(mi));clauses=set()
        for W in R['responses']:
            S['responses']+=1;local=W['local'];assert len(local)==n;G2=[[] for _ in range(6*n)];tp=[]
            def add(u,v):G2[u].append(v);G2[v].append(u)
            for u,state in enumerate(local):
                mask,code,r,b,t,p=state
                assert code==[((mask>>i)&1)|(((mask>>(i+3))&1)<<1) for i in range(3)]
                if u==outer:
                    assert not r and not b and mask==sum(1<<i for i in mi)
                    continue
                r,b=norm(r),norm(b);rs=[j for p in r for j in p];bs=[j for p in b for j in p];assert sorted(rs+bs)==list(range(6));assert sum(1<<j for j in rs)==mask
                assert sorted((len(r),len(b)))==[1,2]
                mn,mj=(r,b) if len(r)==1 else (b,r);a,c=mn[0];assert a<3<=c
                if u not in children:
                    assert all((v<3)==(w<3) for v,w in mj)
                else:
                    assert a!=c-3
                    flip=a>c-3;sw=lambda x:(x+3)%6 if flip else x
                    t0=ts.index(tuple(sorted((a,c-3))));canonical=norm((sw(v),sw(w)) for v,w in mj);choices=perms4(set(range(6))-{sw(a),sw(c)});p0=choices.index(canonical)
                    assert (t0,p0)==(t,p);tp.append((children.index(u),t,p))
                for a,b0 in r+b:add(6*u+a,6*u+b0)
            for u,v in G:
                a=N[u].index(v);b=N[v].index(u)
                for z in range(2):
                    i=a+3*z;j=b+3*z;assert (local[u][0]>>i)&1==(local[v][0]>>j)&1
                    add(6*u+i,6*v+j)
            seen2=set();P=[]
            for u in range(6*n):
                assert len(G2[u])==(1 if u//6==outer else 2)
                if u in seen2:continue
                q=[u];seen2.add(u)
                for v in q:
                    for w in G2[v]:
                        if w not in seen2:seen2.add(w);q.append(w)
                ends=sorted(v%6 for v in q if v//6==outer);assert len(ends)==2
                P.append(tuple(ends))
            assert mi in P;P.remove(mi);z=qs.index(norm(P));assert z==W['q'] and z!=q0
            tp.sort();assert [(t,p) for _,t,p in tp]==list(map(tuple,W['tp']));clauses.add(tuple((3*i+t,p) for i,t,p in tp))
        C=[tuple(tuple(x) for x in c) for c in R['clauses']];assert set(C)==clauses
        def walk(t,a):
            S['certificate_nodes']+=1
            if t[0]=='leaf':
                assert 0<=t[1]<len(C)
                assert all(v in a and a[v]!=p for v,p in C[t[1]])
            else:
                assert t[0]=='branch';v=t[1];assert 0<=v<3*len(children) and v not in a and len(t[2])==3
                for p,b in enumerate(t[2]):walk(b,a|{v:p})
        walk(R['unsat_tree'],{})
    assert seen==required
    return S

if __name__=='__main__':
    paths=sys.argv[1:] or glob.glob('prism-hamilton/notes/*-cegis.json');S=Counter();cover={};st=time.monotonic()
    for file in paths:
        for row in json.load(open(file)):
            S.update(verify(row));S['orbits']+=1
            atom=row['atom'];v=row['children'];k=len(v)
            if atom=='cube':
                orbit={tuple(sorted(sum(((x>>i)&1)<<p[i] for i in range(3)) for x in v)) for p in permutations(range(3))};assert len(orbit)==row['orbit'];cover.setdefault((atom,k),set()).update(orbit)
            else:cover.setdefault((atom,k),set()).update(combinations(range(1,4),k))
    for atom,k in cover:assert cover[atom,k]==set(combinations(range(1,8 if atom=='cube' else 4),k))
    print('INDEPENDENT replay',S,'covered placements',sum(map(len,cover.values())),'seconds',time.monotonic()-st)
