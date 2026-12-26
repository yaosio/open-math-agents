"""Independent exact closed-form state and transition verification, no search."""
from itertools import product
from collections import Counter,defaultdict
import json
from agent_binary_quotient import step,build,canon_height
from agent_uniform_metric_graph import graph,metric
from agent_difference_lift import verify

def safe(H):
    k=len(H)
    return H[0]==0 and all(-3<=H[a]<=0 for a in range(1,k)) and all(-1<=H[a]-H[b]<=2 for a in range(1,k)for b in range(a+1,k))

def advance(H,a):
    return tuple(h+(a==b)-(a==0)for b,h in enumerate(H))

def Yof(H):
    k=len(H);v=[3,0]+[1]*(k-2)
    return tuple(H[a]-H[(a+1)%k]+v[(a+1)%k]-1 for a in range(k))

def Hoff(Y):
    P=[0];k=len(Y)
    for d in Y:P.append(P[-1]+d)
    assert P[-1]==1
    return (0,)+tuple(-p-1 for p in P[1:k])

def maskY(m,k):
    P=[0]+[-int(bool(m&(1<<(a-1))))for a in range(1,k)]+[1]
    return tuple(b-a for a,b in zip(P,P[1:]))

def audit(k):
    # Independently solve the pairwise box formula by direct Cartesian
    # products, all H_i in {-3,-2,-1,0}. No search over plans.
    hs={(0,)+x for x in product(range(-3,1),repeat=k-1)if safe((0,)+x)}
    encoded={}
    for H in hs:
        Y=Yof(H);assert Hoff(Y)==H
        # Check cyclic interval sums explicit.
        assert all(-1<=sum(Y[(a+i)%k]for i in range(ell))<=2 for a in range(k)for ell in range(1,k))
        # Independent definition: valid rotation must have all proper
        # prefix sums -1 or 0. Check ALL rotations for uniqueness.
        R=[]
        for s in range(k):
            U=Y[s:]+Y[:s];p=[sum(U[:j])for j in range(1,k)]
            if all(x in (-1,0)for x in p):
                m=sum((x==-1)<<(j-1)for j,x in enumerate(p,1));R.append((m,s))
        assert len(R)==1 and R[0]==canon_height(H,k)
        assert R[0] not in encoded
        encoded[R[0]]=H
    assert len(encoded)==len(hs)==k*2**(k-1)
    # Check inverse mapping and every possible emission, including
    # rejected transitions, against actual height-bound feasibility.
    for m,s in encoded:
        U=maskY(m,k);Y=U[-s:]+U[:-s] if s else U
        assert Hoff(Y)==encoded[m,s]
        H=encoded[m,s]
        for a in range(k):
            T=advance(H,a);z=step(m,(a-s)%k,k)
            assert (T in hs)==(z is not None),(k,m,s,a,T,z)
            if z:
                M,t=z
                assert encoded[M,(s+t)%k]==T
    # Compare exact quotient graph against our own raw enumeration.
    # Establish that all feasible H are mutually reachable from zero.
    out={H:[(a,advance(H,a))for a in range(k)if advance(H,a)in hs]for H in hs}
    rev=defaultdict(set)
    for H,A in out.items():
        for a,T in A:rev[T].add(H)
    zero=(0,)*k
    def reachable(A):
        S={zero};Q=[zero]
        for H in Q:
            for T in A(H):
                if T not in S:S.add(T);Q.append(T)
        return S
    assert reachable(lambda H:[T for a,T in out[H]])==hs
    assert reachable(lambda H:rev[H])==hs
    B=set()
    for H in hs:
        m,s=canon_height(H,k)
        for a,X in out[H]:
            M,S=canon_height(X,k)
            for b,T in out[X]:
                for c,U in out[T]:
                    l=((b-a)%k)*k+(c-b)%k
                    if l==0 and (H,a,b)!=(zero,0,0):continue
                    B.add(((m,(a-s)%k,(b-s)%k),(M,(b-S)%k,(c-S)%k),l,(s-S)%k))
    R,E,root,p=build(k);A={(R[s],R[t],l,w)for s,t,l,w in E}
    assert A==B and R[root]==((1<<(k-1))-1,0,0)and p==0
    # Also compare official prior graph source, not only its descendant.
    v=[3,0]+[1]*(k-2);h,V,E2,P=graph(v)
    assert h==len(hs)
    X=set()
    for (H,a,b),(J,c,d),l in E2:
        m,s=canon_height(H,k);M,S=canon_height(J,k)
        X.add(((m,(a-s)%k,(b-s)%k),(M,(c-S)%k,(d-S)%k),l,(s-S)%k))
    assert X==A
    return {'k':k,'raw_heights':len(hs),'quotient_heights':2**(k-1),'quotient_vertices':len(R),'quotient_arcs':len(A),'raw_emissions_checked':len(hs)*k}

def audit_witness(k):
    q=json.load(open(f'agent-difference-reach-{k}-uniform-witness.json'))
    W,d,S=q['W'],q['d'],q['S'];n=q['n'];L=len(W)
    assert n==3 and Counter(W)=={i:k for i in range(k)}and W[:3]==[0,0,0] and len(W)==k*k
    assert len({((W[(i+1)%L]-W[i])%k,(W[(i+2)%L]-W[(i+1)%L])%k)for i in range(L)})==L
    H=(0,)*k
    direct=metric([3,0]+[1]*(k-2))
    # Every step checked against actual height and independently recovered
    # binary state. Need NOT build huge quotient graph (no search).
    states=[]
    for a in W:
        assert safe(H)
        m,s=canon_height(H,k)
        z=step(m,(a-s)%k,k);assert z is not None
        T=advance(H,a);M,S0=canon_height(T,k)
        assert (M,S0)==(z[0],(s+z[1])%k)
        states.append((H,m,s))
        H=T
    assert H==(0,)*k
    ok,_,Wfull=verify(W,k,n,d);assert ok
    # The original stored Euler word independently checked.
    assert len(S)==k**3 and len({tuple((S[(i+j)%len(S)]for j in range(3)))for i in range(len(S))})==len(S)
    P=[[0]*k]
    for a in S:
        row=P[-1][:];row[a]+=1;P.append(row)
    assert len(set(P[-1]))==1
    assert max(max(row[a]-row[b]for row in P)-min(row[a]-row[b]for row in P)for a in range(k)for b in range(k))==3
    ok,_,S1=verify(W,k,n,direct);assert ok
    return {'k':k,'witness_steps':len(states),'verified_full_length':len(S),'exact_discrepancy':3}
if __name__=='__main__':
    for k in range(3,8):print('exact graph and transitions',audit(k),flush=True)
    for k in (9,10):print('witness',audit_witness(k),flush=True)
