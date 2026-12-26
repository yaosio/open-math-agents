"""Enumerate translation-invariant directed finite metric offsets C(d), with
C(d)+C(-d)=n and triangle inequality. Nonzero offsets must be strictly
between 0 and n (iterate any zero along its finite cyclic subgroup). Quotient
by multiplicative units, anchor at the pure-zero run, solve symmetry-reduced
flow. This covers these invariant boxes, not all de Bruijn sequences."""
import itertools,math,time,json,sys,numpy as np
from dbflow_symmetry import solve,affine

def boxes(k,n):
    if k%2==0 and n%2: return
    seen=set()
    units=[u for u in range(1,k)if math.gcd(u,k)==1]
    for vals in itertools.product(range(1,n),repeat=(k-1)//2):
        c=[0]*k
        for i,x in enumerate(vals,1):c[i]=x;c[k-i]=n-x
        if k%2==0:c[k//2]=n//2
        if any(c[a]+c[b]<c[(a+b)%k]for a,b in itertools.product(range(k),repeat=2)):continue
        key=min(tuple(c[(i*u)%k]for i in range(k))for u in units)
        if key in seen:continue
        seen.add(key);T=np.zeros((k-1,k-1),dtype=np.int8)
        for a,b in itertools.permutations(range(1,k),2):T[a-1,b-1]=n-c[(b-a)%k]-c[a]+c[b]
        assert affine(k,n,T,[(a+1)%k for a in range(k)])is not None
        yield c,T
if __name__=='__main__':
    n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);t=time.perf_counter()
    bs=list(boxes(k,n));print('classes',len(bs),flush=True)
    def rank(cT):
        c,T=cT
        # exact number of potential vectors; quotient graph build later.
        vals=np.array(list(itertools.product(range(n+1),repeat=k-1)),dtype=np.int8)
        ok=np.ones(len(vals),dtype=bool)
        for i,j in itertools.combinations(range(k-1),2):
            d=vals[:,i]-vals[:,j];ok &= (d>=-T[i,j])&(d<=n-T[i,j])
        return int(ok.sum())
    for c,T in sorted(bs,key=rank):
        w,r,stats=solve(k,n,T,[(a+1)%k for a in range(k)],budget)
        print(n,k,c,r,stats,'time',round(time.perf_counter()-t,3),flush=True)
        if w:json.dump({'T':T.tolist(),'C':c,'word':w},open(f'dbflow-cyclic-box-{n}-{k}.json','w'));break
