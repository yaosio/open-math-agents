"""Translation-equivariant interleaving of n cyclic lanes, grouped by
stride d coprime to k. Each lane individually has interval discrepancy <=1;
their interleaving has <=n. Direct voltage quotient of token-count + history
graph; symmetric flow search restricted to these lanes."""
import sys,time,math,itertools,json
from collections import Counter,defaultdict
import dbflow_voltage as volt

def graph(k,n,strides,cap=200000):
    assert len(strides)==n and all(math.gcd(k,d)==1 for d in strides)
    groups=sorted(Counter(strides).items())
    # State immediately before last 0 in a pure run of n zeros.
    root=[]
    last=len(groups)-1
    for j,(d,m) in enumerate(groups):
        a=[0]*k;a[d]=m-(j==last);a[0]=int(j==last);root.append(tuple(a))
    root=(tuple(root),(0,)*(n-1))
    V=[root];ix={root:0};E=[]
    for i,(P,h) in enumerate(V):
        if len(V)>cap:return None,None
        seen=set()
        for j,(d,m) in enumerate(groups):
            for a in range(k):
                if not P[j][a]:continue
                Q=[list(z)for z in P];Q[j][a]-=1;Q[j][(a+d)%k]+=1
                hh=h[1:]+(a,);r=hh[0]
                Q=tuple(tuple(z[(b+r)%k]for b in range(k))for z in Q);hh=tuple((b-r)%k for b in hh)
                v=(Q,hh)
                if v not in ix:ix[v]=len(V);V.append(v)
                l=0
                for b in h+(a,):l=l*k+b
                e=(i,ix[v],l,a,r)
                if e not in seen:seen.add(e);E.append(e)
    inc=[[]for _ in V]
    for a,b,l,z,r in E:inc[b].append(a)
    q=[0];seen={0}
    for b in q:
        for a in inc[b]:
            if a not in seen:seen.add(a);q.append(a)
    ids={v:i for i,v in enumerate(sorted(seen))}
    return [V[v]for v in sorted(seen)],[(ids[a],ids[b],l,z,r)for a,b,l,z,r in E if a in seen and b in seen]
if __name__=='__main__':
    k=int(sys.argv[1]);n=int(sys.argv[2]);budget=int(sys.argv[3]);D=[d for d in range(1,k)if math.gcd(d,k)==1];seen=set();cases=[]
    # common multiplier relabeling of all lane strides, exact orbit quotient.
    for s in itertools.combinations_with_replacement(D,n):
        key=min(tuple(sorted((u*d)%k for d in s))for u in D)
        if key in seen:continue
        seen.add(key);cases.append(s)
    cases.sort(key=lambda x:(len(set(x)),x))
    print('stride multisets',len(cases),flush=True);t=time.perf_counter()
    for s in cases:
        volt.qgraph=lambda k,n,C:graph(k,n,s)
        w,r,stats=volt.solve(k,n,None,budget)
        print(k,n,s,r,stats,'sec',round(time.perf_counter()-t,3),flush=True)
        if w:json.dump({'strides':s,'word':w},open(f'dbflow-token-voltage-{n}-{k}.json','w'));break
        if time.perf_counter()-t>180:break
