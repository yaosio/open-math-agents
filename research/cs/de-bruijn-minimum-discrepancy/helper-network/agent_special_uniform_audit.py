"""Independent audit of the uniform-contact gauge and exact metric reconstruction."""
from math import gcd
from collections import Counter
from itertools import product
import json
from agent_difference_lift import verify

FILES=[('agent-difference-lift-5.json',(1,14,9)),
       ('difference-reach-6-witness.json',(1,17,8)),
       ('agent-difference-reach-7-witness.json',(1,0,17)),
       ('agent-difference-reach-8-witness.json',(3,19,34))]

def audit(W,k,n,old,trip):
    r,t,u=trip;L=len(W)
    assert gcd(r,k)==1 and W[:n]==[0]*n and Counter(W)=={a:L//k for a in range(k)}
    assert all(W[(t+i)%L]==(W[(u+i)%L]+r)%k for i in range(n-1))
    P=[];C=[0]*k
    for a in W:P.append(C[:]);C[a]+=1
    def shift(v,j):return tuple(v[(a-j)%k]for a in range(k))
    def add(v,w):return tuple(a+b for a,b in zip(v,w))
    def sub(v,w):return tuple(a-b for a,b in zip(v,w))
    def q(v):return tuple(x-v[0]for x in v)
    v=sub(P[t],shift(P[u],r))
    # Explicitly iterate ALL k edges, proving closure directly.
    H={0:(0,)*k};j=0
    for i in range(k):
        J=(j+r)%k
        nxt=add(H[j],shift(v,j))
        if J==0:assert len(set(nxt))==1 and nxt[0]==t-u
        else:
            assert J not in H
            H[J]=nxt
        j=J
    assert len(H)==k
    d=[[H[j][a]-H[j][j]for a in range(k)]for j in range(k)]
    assert all(d[a][a]==0 for a in range(k))
    assert all(0<=d[a][b]<=n and d[a][b]+d[b][a]==n for a,b in product(range(k),repeat=2)if a!=b)
    assert all(d[a][c]<=d[a][b]+d[b][c]for a,b,c in product(range(k),repeat=3))
    for j in range(k):
        for s in range(L):
            G=add(d[j],shift(P[s],j))
            assert all(-d[a][b]<=G[a]-G[b]<=n-d[a][b]for a,b in product(range(k),repeat=2))
        assert q(add(d[j],shift(P[t],j)))==q(add(d[(j+r)%k],shift(P[u],(j+r)%k)))
    old_uniform=all(q(add(old[j],shift(P[t],j)))==q(add(old[(j+r)%k],shift(P[u],(j+r)%k)))for j in range(k))
    gauge=[[old[j][a]-old[0][a]+old[0][j]for a in range(k)]for j in range(k)]
    # Gauge shift preserves the exact shape of the old contact graph.
    assert all(0<=gauge[a][b]<=n and gauge[a][b]+gauge[b][a]==n for a,b in product(range(k),repeat=2)if a!=b)
    for j in range(k):
        for s in range(L):
            G=add(old[j],shift(P[s],j));F=add(gauge[j],shift(P[s],j))
            assert q(F)==q(sub(G,old[0]))
            assert all(-gauge[a][b]<=F[a]-F[b]<=n-gauge[a][b]for a,b in product(range(k),repeat=2))
    same_gauge=gauge==d
    assert same_gauge==old_uniform
    ok,ct,S=verify(W,k,n,d);assert ok
    ok0,ct0,_=verify(W,k,n,gauge);assert ok0
    _,ctA,_=verify(W,k,n,old);assert ctA==ct0
    # Independent cyclic discrepancy check, all intervals not just extrema.
    # n=3, k≤8 => at most 512 starts, 512 lengths, 8 min/max updates.
    peak=0
    for s in range(len(S)):
        C=[0]*k
        for ell in range(len(S)):
            C[S[(s+ell)%len(S)]]+=1
            peak=max(peak,max(C)-min(C))
    assert peak==n
    return {'k':k,'r':r,'t':t,'u':u,'all_translate_contacts':k,
            'closure_vector':t-u,'d0':d[0],'d':d,'old_uniform':old_uniform,'equals_old_after_gauge':same_gauge,
            'verified_euler_length':len(S),'exact_discrepancy':peak,'contacts':ct}

if __name__=='__main__':
    out=[]
    for f,trip in FILES:
        data=json.load(open(f));q=audit(data['W'],data['k'],data['n'],data['d'],trip)
        print({k:v for k,v in q.items()if k!='d'},flush=True);out.append(q)
    json.dump(out,open('agent-special-uniform-audit.json','w'),indent=2)
