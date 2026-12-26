"""Necessary finite height-state presolver for order-three lifts.
Metric averaging permits cyclic rational distances (denominator k).
No giant path enumeration: check SCC of zero height, all possible triples,
and Hall capacitated matching of required difference pairs to emitted letters.
"""
from itertools import product
from collections import defaultdict,Counter,deque
from agent_difference_lift import cyclic_box

def bounds(v,k,n=3):
    # v[r] = k*dbar_r; all arithmetic exact.
    lo=[[(v[b]-v[a]-v[(b-a)%k]+k-1)//k for b in range(k)]for a in range(k)]
    hi=[[(n*k+v[b]-v[a]-v[(b-a)%k])//k for b in range(k)]for a in range(k)]
    return lo,hi

def hall(options,k):
    # One first/second/third letter assignment per required difference
    # pair, each letter has k slots. Hall via augmenting paths.
    owners=[None]*(k*k)
    def assign(i,seen):
        for a in options[i]:
            for j in range(k*a,k*(a+1)):
                if j in seen:continue
                seen.add(j)
                if owners[j] is None or assign(owners[j],seen):
                    owners[j]=i;return True
        return False
    return all(assign(i,set())for i in sorted(range(k*k),key=lambda i:len(options[i])))

def presolve(v,k,n=3):
    lo,hi=bounds(v,k,n)
    start=(0,)*k
    def exists(H):
        return all(lo[a][b]<=H[a]-H[b]<=hi[a][b]for a in range(k)for b in range(k))
    Q=[start];G={};rev=defaultdict(set)
    for H in Q:
        g={}
        for a in range(k):
            T=tuple(H[b]+int(a==b)-int(a==0)for b in range(k))
            if exists(T):
                g[a]=T;rev[T].add(H)
                if T not in G and T not in Q:Q.append(T)
        G[H]=g
    back={start};R=[start]
    for H in R:
        for T in rev[H]:
            if T not in back:back.add(T);R.append(T)
    choices=[set()for _ in range(k*k)]
    for H in back:
        for a,V in G[H].items():
            if V not in back:continue
            for b,T in G[V].items():
                if T not in back:continue
                for c,U in G[T].items():
                    if U in back:choices[((b-a)%k)*k+(c-b)%k].add((a,b,c))
    missing=[divmod(i,k)for i,S in enumerate(choices) if not S]
    if missing:return 'missing pair',len(back),missing
    for p in range(3):
        if not hall([set(t[p]for t in S)for S in choices],k):
            return 'Hall '+str(p),len(back),[]
    return 'survives',len(back),Counter(map(len,choices))

def metrics(k,n=3):
    for w in product(range(n*k+1),repeat=(k-1)//2):
        v=[0]+list(w)
        if k%2==0:
            assert n*k%2==0
            v.append(n*k//2)
        v += [n*k-x for x in w[::-1]]
        if all(v[(a+b)%k]<=v[a]+v[b]for a in range(k)for b in range(k)):yield v
if __name__=='__main__':
    import time,sys
    for k in map(int,sys.argv[1:] or [5,6,7,8]):
        t=time.monotonic()
        if k%2:
            d=cyclic_box(k);print(k,'simple cyclic',presolve([k*x for x in d[0]],k),flush=True)
        else:
            v=[0]+[k]*(k//2-1)+[3*k//2]+[2*k]*(k//2-1)
            print(k,'antipodal average',presolve(v,k),flush=True)
        if k<=6:
            C=Counter();seen=set();survive=[]
            for v in metrics(k):
                lo,hi=bounds(v,k);key=tuple(map(tuple,lo)),tuple(map(tuple,hi))
                if key in seen:continue
                seen.add(key);z=presolve(v,k);C[z[0]]+=1
                if z[0]=='survives':survive.append(v)
            print(k,'distinct rounded cyclic metrics',len(seen),C,'surviving representatives',survive,'sec',round(time.monotonic()-t,3),flush=True)
