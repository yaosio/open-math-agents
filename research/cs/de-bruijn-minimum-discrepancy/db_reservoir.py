"""Extract minimal nonnegative cyclic-buffer histogram z(t) from any
known balanced DB word and chosen cyclic order of symbols.
H_a=P_{prev(a)}-P_a+C_a, z=H-hist(next n letters), C_a chosen componentwise
minimal so z>=0. z'=z+e_{next(head)}-e_{append}; constant total r.
This diagnoses how many buffer tokens are actually needed and how many
increment-register orbits have constant buffer.
"""
import itertools,json,numpy as np,sys,time
def extract(w,k,n,order):
    N=len(w);P=np.zeros((N+1,k),dtype=np.int32);h=np.zeros((N,k),dtype=np.int32)
    for i,x in enumerate(w):P[i+1]=P[i];P[i+1,x]+=1
    ww=w+w[:n-1]
    for i in range(N):
        for a in ww[i:i+n]:h[i,a]+=1
    prev=np.zeros(k,dtype=np.int32);nex=np.zeros(k,dtype=np.int32)
    for a,b in zip(order,order[1:]+order[:1]):prev[b]=a;nex[a]=b
    H=P[:-1,prev]-P[:-1]
    Cs=-(H-h).min(axis=0);z=H-h+Cs
    r=int(z[0].sum());assert np.all(z>=0)and np.all(z.sum(axis=1)==r)
    return r,z,H+Cs,prev,nex
def orbit_summary(w,k,n,order,z,nex):
    N=k**n;H=k**(n-1);ww=w+w[:n-1];mp={sum(ww[i+j]*k**(n-1-j)for j in range(n)):tuple(z[i])for i in range(N)}
    assert len(mp)==N
    F=lambda s:s%H*k+nex[s//H]
    seen=set();counts=[0,0,0]
    for s in range(N):
        if s in seen:continue
        zset=set();u=s;q=[]
        while u not in seen:seen.add(u);q.append(u);zset.add(mp[u]);u=F(u)
        counts[0]+=1;counts[1]+=len(zset)==1;counts[2]+=len(q)if len(zset)==1 else 0
    return counts
if __name__=='__main__':
    for fn,k,n in [('dbboxSAT-3-5-order.json',5,3),('dbavg-3-5-anchorcyclic.json',5,3),('dbflow-poset-word.json',6,3),('dblane-3-4-mixed.json',4,3)]:
        w=json.load(open(fn));w=w.get('word',w)if isinstance(w,dict)else w
        best=None
        for p in itertools.permutations(range(1,k)):
            order=(0,)+p;r,z,H,prev,nex=extract(w,k,n,order)
            if best is None or r<best[0]:
                best=(r,order,z,H,nex)
        r,order,z,H,nex=best
        print(fn,'min tokens',r,'order',order,'buffer types',len({tuple(v)for v in z}),'orbit summary',orbit_summary(w,k,n,order,z,nex),'max token coordinate',z.max(),flush=True)
        # For every cyclic proper interval record extrema; n width exactly.
        bounds=[]
        for i in range(k):
            for j in range(1,k):
                I=[order[(i+t)%k]for t in range(j)];a=H[:,I].sum(axis=1);bounds.append((i,j,int(a.min()),int(a.max())))
        json.dump({'r':r,'order':order,'z':z.tolist(),'bounds':bounds},open(fn.replace('.json','-reservoir.json'),'w'))
