"""Voltage graph constructor caching potential-only transitions; exact BFS
order and arcs match dbflow_voltage.qgraph. No heuristic cuts."""
import sys,time,numpy as np
from functools import lru_cache
from dbflow_voltage import *
def qgraph_fast(k,n,C,cap=200000):
    U=[[n-C[(b-a)%k]for b in range(k)]for a in range(k)]
    root=(tuple([0]+[C[a]-(n-1)for a in range(1,k)]),(0,)*(n-1))
    @lru_cache(maxsize=None)
    def allowed(Y):
        return tuple(a for a in range(k) if all(Y[a]-Y[b]<U[a][b]for b in range(k)if b!=a))
    @lru_cache(maxsize=100000)
    def trans(Y,a,r):
        if a==0:Z=[0]+[Y[b]-1 for b in range(1,k)]
        else:Z=list(Y);Z[a]+=1
        z0=Z[r];return tuple(Z[(b+r)%k]-z0 for b in range(k))
    V=[root];ix={root:0};E=[]
    for i,(Y,h)in enumerate(V):
        if len(V)>cap:return None,None
        for a in allowed(Y):
            hh=h[1:]+(a,);r=hh[0];hh=tuple((b-r)%k for b in hh)
            v=(trans(Y,a,r),hh)
            if v not in ix:ix[v]=len(V);V.append(v)
            l=0
            for b in h+(a,):l=l*k+b
            E.append((i,ix[v],l,a,r))
    inc=[[]for _ in V]
    for a,b,l,z,r in E:inc[b].append(a)
    q=[0];seen={0}
    for b in q:
        for a in inc[b]:
            if a not in seen:seen.add(a);q.append(a)
    ids={v:i for i,v in enumerate(sorted(seen))}
    return [V[v]for v in sorted(seen)],[(ids[a],ids[b],l,z,r)for a,b,l,z,r in E if a in seen and b in seen]
if __name__=='__main__':
    for n,k in [(3,7),(4,5),(3,9),(3,11)]:
        C=paley(k,n)if k%4==3 else [0]+[n//2 if a<=k//2 else n-n//2 for a in range(1,k)]
        t=time.perf_counter();A=qgraph(k,n,C);t1=time.perf_counter()-t
        t=time.perf_counter();B=qgraph_fast(k,n,C);t2=time.perf_counter()-t
        assert A==B
        print(n,k,'V/E',len(A[0])if A[0] else 0,len(A[1])if A[1] else 0,'old',round(t1,4),'new',round(t2,4),flush=True)
