"""Targeted exact falsification of averaged-box and contact presolver on known witnesses."""
from collections import Counter,defaultdict
from itertools import combinations,product
import json
from math import gcd
from agent_difference_lift import verify
from agent_difference_presolve import bounds,presolve,metrics
from agent_contact_metric_fast import solve
from agent_difference_lp_audit import exact_graph

def audit(W,d,k,n=3):
    L=len(W);assert W[:n]==[0]*n and Counter(W)=={i:k for i in range(k)}
    D=[(W[(i+1)%L]-W[i])%k for i in range(L)]
    assert len({(D[i],D[(i+1)%L])for i in range(L)})==L
    # An independent direct check of averaged bounds using exact integers.
    v=[sum(d[a][(a+r)%k]for a in range(k))for r in range(k)]
    assert v[0]==0 and all(v[r]+v[-r%k]==k*n for r in range(1,k))
    assert all(v[(a+b)%k]<=v[a]+v[b]for a in range(k)for b in range(k))
    assert any(v==x for x in metrics(k,n))
    lo,hi=bounds(v,k,n)
    C=[0]*k;P=[];ctx=defaultdict(list);mn=[[0]*k for _ in range(k)];mx=[[0]*k for _ in range(k)]
    for t,x in enumerate(W):
        P.append(C[:])
        # Verify all translated boxes AND cyclic-average inequality direct.
        for j in range(k):
            G=[d[j][a]+C[(a-j)%k]for a in range(k)]
            assert all(-d[a][b]<=G[a]-G[b]<=n-d[a][b]for a,b in product(range(k),repeat=2))
            av=[v[(a-j)%k]+k*C[(a-j)%k]for a in range(k)]
            assert all(-v[(b-a)%k]<=av[a]-av[b]<=k*n-v[(b-a)%k]for a,b in product(range(k),repeat=2))
            ctx[tuple((W[(t+i)%L]+j)%k for i in range(n-1))].append((j,t))
        assert all(lo[a][b]<=C[a]-C[b]<=hi[a][b]for a,b in product(range(k),repeat=2))
        C[x]+=1
        for a,b in product(range(k),repeat=2):
            mn[a][b]=min(mn[a][b],C[a]-C[b]);mx[a][b]=max(mx[a][b],C[a]-C[b])
    result=presolve(v,k,n);assert result[0]=='survives',(v,result)
    # Check every possible cross-translate context contact, including
    # rejected ones, against independent actual G equality.
    actual=[];kept=[];stages=Counter()
    for occ in ctx.values():
        for (j,t),(h,s) in combinations(occ,2):
            if j==h:continue
            G=[d[j][a]+P[t][(a-j)%k]for a in range(k)]
            H=[d[h][a]+P[s][(a-h)%k]for a in range(k)]
            true=len({G[a]-H[a]for a in range(k)})==1
            if true:actual.append((j,t,h,s))
            # Reproduce the tested contact filter arithmetic, not solve's
            # MILP. Compare each stage against exact independent equality.
            simple=P[t][0]-P[t][(h-j)%k]-P[s][(j-h)%k]+P[s][0]==n
            if not simple:
                assert not true,('pure contact filter',j,t,h,s)
                stages['first endpoint reject']+=1;continue
            okay=True
            for a in range(k):
                if a in (j,h):continue
                T=P[s][(a-h)%k]-P[s][(j-h)%k]-P[t][(a-j)%k]+P[t][0]
                for z,x,y in ((h,j,a),(j,a,h),(a,h,j)):
                    if not -mn[(x-z)%k][(y-z)%k]<=T<=n-mx[(x-z)%k][(y-z)%k]:okay=False
                    if not -mn[(y-z)%k][(x-z)%k]<=n-T<=n-mx[(y-z)%k][(x-z)%k]:okay=False
            if not okay:
                assert not true,('contact triple filter',j,t,h,s)
                stages['triple reject']+=1;continue
            for a in range(1,k):
                coeff=Counter()
                for i,c in [((j,a),1),((j,0),-1),((h,a),-1),((h,0),1)]:
                    if i[0]!=i[1]:coeff[i]+=c
                delta=P[s][(a-h)%k]-P[s][-h%k]-P[t][(a-j)%k]+P[t][-j%k]
                lower=n*sum(min(0,c)for c in coeff.values());upper=n*sum(max(0,c)for c in coeff.values())
                if not lower<=delta<=upper:okay=False
                if true:assert sum(d[x][y]*c for (x,y),c in coeff.items())==delta
            if not okay:
                assert not true,('coefficient interval filter',j,t,h,s)
                stages['coefficient range reject']+=1;continue
            kept.append((j,t,h,s));stages['keep']+=1
    assert set(actual)<=set(kept)
    for mask in range(1,1<<(k-1)):
        cut=mask<<1
        assert any((cut>>j&1)!=(cut>>h&1)for j,t,h,s in actual)
        assert any((cut>>j&1)!=(cut>>h&1)for j,t,h,s in kept)
    # Confirm even the anchored circulation graph retains all actual
    # geodesic edges (and existing exact LP cuts do not reject k6's box).
    H=[tuple(x-row[0] for x in row)for row in P]
    cyc=[]
    for i,a in enumerate(W):
        b,c=W[(i+1)%L],W[(i+2)%L]
        cyc.append(((H[i],a,b),(H[(i+1)%L],b,c),((b-a)%k)*k+(c-b)%k))
    for anchor in (False,True):
        _,_,E=exact_graph(k,v,anchor)
        assert set(cyc)<=set(E)
        if k==6:
            lp=json.load(open('agent-difference-lp-audit-6'+('-anchor'if anchor else '')+'.json'))
            assert all(bounds(u,k)!=bounds(v,k)for u,Y in lp['cuts'])
            assert any(bounds(u,k)==bounds(v,k)for u in lp['survivors'])
    ok,ct,S=verify(W,k,n,d);assert ok
    return {'k':k,'v':v,'scc':result[1],'actual_contacts':len(actual),'prefilter':dict(stages),
            'true_edges':sum(map(len,ct))//2, 'all_cuts':(1<<(k-1))-1,
            'cycle arcs survived two circulation graphs':len(cyc),'LP rounded box checked':k==6}

if __name__=='__main__':
    for fn in ['agent-difference-lift-5.json','difference-reach-6-witness.json','agent-difference-reach-7-witness.json']:
        q=json.load(open(fn));W,d,k,n=(q[x]for x in ('W','d','k','n'))
        for m in range(1,k):
            if gcd(m,k)>1:continue
            inv=pow(m,-1,k);Wp=[m*a%k for a in W];dp=[[d[inv*a%k][inv*b%k]for b in range(k)]for a in range(k)]
            print('exact audit',fn,'alphabet multiplier',m,audit(Wp,dp,k,n),flush=True)
        r=solve(W,k,n,cap=5)
        print('actual solver',k,{a:b for a,b in r.items()if a not in ('d','ct','S')},'witness',bool(r.get('S')),flush=True)
        # Timeout is not a mathematical exclusion.
