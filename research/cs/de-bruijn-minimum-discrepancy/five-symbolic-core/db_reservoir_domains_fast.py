"""Exact constant-buffer domains of increment-register orbits. A cyclic
interval of j letters has augmented histogram count in [lo[j],lo[j]+n],
where total histogram+buffer is n+r and lo[k-j]=r-lo[j]."""
import numpy as np,itertools,sys,time,json
def comps(r,k):
    if k==1:yield (r,);return
    for a in range(r+1):
        for b in comps(r-a,k-1):yield (a,)+b
def domains(n,k,r,lo):
    N=k**n; W=np.empty((N,n),np.int8); x=np.arange(N,dtype=np.int64)
    for j in range(n):W[:,j]=(x//k**(n-1-j))%k
    del x
    H=np.stack([(W==a).sum(axis=1,dtype=np.int16)for a in range(k)],axis=1)
    B=np.array(list(comps(r,k)),dtype=np.int8)
    m=k**(n-1);L=k**n;F=lambda s:s%m*k+(s//m+1)%k
    I=[[(a+i)%k for i in range(j)]for j in range(1,k//2+1)for a in range(k)]
    IH=np.stack([H[:,x].sum(axis=1,dtype=np.int16)for x in I],axis=1)
    IB=np.stack([B[:,x].sum(axis=1,dtype=np.int16)for x in I],axis=1)
    lower=np.repeat(np.array(lo),k)
    O=[];oid=[-1]*L;D=[];cache={}
    for s in range(L):
        if oid[s]>=0:continue
        q=[];a=s
        while oid[a]<0:oid[a]=len(O);q.append(a);a=F(a)
        O.append(q)
        mn=IH[q].min(axis=0);mx=IH[q].max(axis=0)
        key=tuple(np.maximum(0,lower-mn))+tuple(np.minimum(r,lower+n-mx))
        if key not in cache:cache[key]=np.flatnonzero(np.all((IB>=lower-mn)&(IB<=lower+n-mx),axis=1)).tolist()
        D.append(cache[key])
    return W,B,O,oid,D,I,IH,IB,lower
if __name__=='__main__':
    n,k=map(int,sys.argv[1:3]);R=int(sys.argv[3]);best=None;st=time.perf_counter()
    for r in range(1,R+1):
        for lo in itertools.product(range(r+1),repeat=k//2):
            if k%2==0 and 2*lo[-1]!=r:continue
            W,B,O,oid,D,*_=domains(n,k,r,lo)
            bad=sum(not d for d in D);mass=sum(len(O[i])for i,d in enumerate(D)if not d)
            score=(mass,bad,r,-sum(map(len,D)))
            if best is None or score<best[0]:
                best=(score,lo);print(n,k,'new best',best,'out of',len(O),len(B),'sec',round(time.perf_counter()-st,3),flush=True)
    print('final',best,flush=True)
