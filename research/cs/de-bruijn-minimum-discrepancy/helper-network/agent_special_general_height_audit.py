"""Independent finite controls and closed forms for the general DP/Burnside."""
from itertools import product
from collections import Counter
from math import gcd,comb
from general_uniform_height_count import raw,quotient
from agent_uniform_metric_graph import metric
from agent_suffix_gadget import suffix
from agent_binary_quotient import canon_height,step

def good(y,c):
    k=len(y);S=sum(y)
    return all(-c<=sum(y[(i+j)%k]for j in range(ell))<=S+c for i in range(k)for ell in range(1,k))

def controls(k,n,c):
    S=n-2*c
    Y=set()
    for p in product(range(-c,S+c+1),repeat=k-1):
        P=(0,)+p+(S,);y=tuple(P[i+1]-P[i]for i in range(k))
        if good(y,c):Y.add(y)
    assert raw(k,n,c)==len(Y)
    assert quotient(k,n,c)==len({min(y[j:]+y[:j]for j in range(k))for y in Y})
    for r in range(k):
        q=k//gcd(k,r)
        actual=sum(y[r:]+y[:r]==y for y in Y)
        expected=raw(k//q,2*c+S//q,c) if S%q==0 else 0
        assert actual==expected,(k,n,c,r,actual,expected)
    # Independent direct gauge metric box; equivalently p_j=−H_j−c.
    if k>=2:
        v=[n,0]+[c]*(k-2)
        d=metric(v)
        assert all(0<=d[a][b]<=n and d[a][b]+d[b][a]==n for a in range(k)for b in range(k)if a!=b)
        for p in product(range(-c,S+c+1),repeat=k-1):
            H=(0,)+tuple(-x-c for x in p)
            P=(0,)+p+(S,)
            yy=tuple(P[i+1]-P[i]for i in range(k))
            safe=all(-d[a][b]<=d[j][a]-d[j][b]+H[(a-j)%k]-H[(b-j)%k]<=n-d[a][b]
                     for j in range(k)for a in range(k)for b in range(k))
            assert safe==(yy in Y)
    return len(Y)

def suffix_audit(k):
    S,Z=suffix(k);L=len(S)
    # Independent deficits and exact contact reconstruction, not relying
    # on the suffix routine's internal asserts or full quotient graph.
    q=[0,2]+[1]*(k-3)+[3];H=[tuple(-x for x in q)]
    assert Counter(S)==Counter({a:q[a]for a in range(1,k)})
    D=[(b-a)%k for a,b in zip(S+[0],S[1:]+[0,0])]
    Z2=[a*k+b for a,b in zip(D,D[1:])]
    assert len(D)==k+3 and Z==Z2 and len(set(Z2))==k+2 and 0 not in Z2
    for a in S:
        q[a]-=1;H.append(tuple(-x for x in q))
    assert H[-1]==(0,)*k
    for X in H:
        assert all(-3<=x<=0 for x in X) and all(-1<=X[a]-X[b]<=2 for a in range(1,k)for b in range(a+1,k))
    assert tuple(H[-2][a]-H[0][(a-1)%k]for a in range(k))==(3,0)+ (1,)*(k-2)
    assert (S[-1],0)==((S[0]+1)%k,(S[1]+1)%k)
    # Exact quotient initial and terminal phases with full suffix replay.
    m,s=canon_height(H[0],k);assert (m,s)==(((1<<(k-1))-1)^2,k-1)
    M=m;shift=s
    for i,a in enumerate(S):
        z=step(M,(a-shift)%k,k);assert z
        M,inc=z;shift=(shift+inc)%k
        assert canon_height(H[i+1],k)==(M,shift)
    assert (M,shift)==((1<<(k-1))-1,0)
    # Pure label Euler test: suffix chain from k−2 to 0 plus anchor.
    assert D[0]==k-2 and D[-1]==0
    lossout=Counter(a for a,b in map(lambda x:divmod(x,k),[0]+Z))
    lossin=Counter(b for a,b in map(lambda x:divmod(x,k),[0]+Z))
    if k>=9:assert max(lossout.values())<=4 and max(lossin.values())<=4
    return max(lossout.values()),max(lossin.values())

if __name__=='__main__':
    cases=0
    for k in range(1,7):
        for n in range(0,6):
            for c in range(n//2+1):
                controls(k,n,c);cases+=1
    print('raw, orbit counts, individual fixed rotations, direct box all tested',cases)
    for k in (1,2,3,4,5,6,7,8,12,20,40,100):
        for c in range(6):
            assert raw(k,2*c,c)==(c+1)**k-c**k
            # Independent totient by enumerating all rotation shifts,
            # no grouping by q, using difference of necklace counts.
            q_expected=sum((c+1)**gcd(k,r)-c**gcd(k,r)for r in range(k))//k
            assert quotient(k,2*c,c)==q_expected
        for S in range(8):assert raw(k,S,0)==comb(k+S-1,k-1)
    print('S=0 and c=0 special closed forms passed')
    for k in range(5,101):suffix_audit(k)
    print('Suffix safety, labels, phase, contact, row/column loss passed k=5..100')
