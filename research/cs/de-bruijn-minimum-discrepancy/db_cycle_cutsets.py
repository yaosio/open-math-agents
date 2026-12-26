"""Necessary cut-set hitting condition for exact rearrangements of a fixed DB
cycle. Any original interval containing no internal cut survives unchanged.
For every pair with width n+1, each violating arc yields a tail-set to hit.
All supersets of another required mask are redundant. Only conditionally
screening local rearrangements, not a global nonexistence proof."""
import json,itertools,time,sys
def masks(w,k,n):
    N=len(w);H=k**(n-1)
    z=w+w[:n];tails=[sum(z[i+j]*k**(n-1-j)for j in range(1,n))for i in range(N)]
    # window starting at i has cut after i (head), tail=word i+1..i+n-1
    out={}
    for a,b in itertools.combinations(range(k),2):
        P=[0]
        for x in w+w:P.append(P[-1]+(x==a)-(x==b))
        if max(P)-min(P)<=n:continue
        S=set()
        for i in range(N):
            mask=0
            for j in range(i+1,i+N+1):
                if j>i+1:mask|=1<<tails[(j-2)%N]
                if abs(P[j]-P[i])>n:S.add(mask)
        M=[]
        for x in sorted(S,key=lambda x:(x.bit_count(),x)):
            if not any(y&x==y for y in M):M.append(x)
        out[(a,b)]=M
    return out
if __name__=='__main__':
    k=int(sys.argv[1]);n=int(sys.argv[2]);w=json.load(open(sys.argv[3]));maxsize=int(sys.argv[4])if len(sys.argv)>4 else 4
    X=masks(w,k,n);H=k**(n-1);st=time.perf_counter()
    print('violating pairs',len(X),'minimal masks per pair',[(ab,len(M),min(x.bit_count()for x in M))for ab,M in X.items()],flush=True)
    M=list(X.values());ret=[]
    for r in range(1,maxsize+1):
        hist=[0]*(len(M)+1);full=[]
        for c in itertools.combinations(range(H),r):
            mask=sum(1<<x for x in c)
            q=sum(all(x&mask for x in A)for A in M);hist[q]+=1
            if q==len(M):full.append(c)
        print('size',r,'can-fix-pair count histogram',hist,'total',sum(hist),'all',len(full),'seconds',round(time.perf_counter()-st,3),flush=True)
        json.dump(full,open(f'db-cycle-cutsets-{n}-{k}-{r}.json','w'))
    json.dump({f'{a},{b}':v for (a,b),v in X.items()},open(f'db-cycle-cutmasks-{n}-{k}.json','w'))
