"""Count all tail cutsets satisfying all necessary violating-arc hitting
requirements by grouping tails with identical coverage signatures. Multiplicity
is restored with binomial coefficients; no iteration over choose(H,d) subsets.
Optional bounded enumeration for exact local target searches."""
import json,sys,time,itertools,math
from collections import Counter
from db_cycle_cutsets import masks
def minimal(X):
    M=[]
    for x in sorted(set(X),key=lambda x:(x.bit_count(),x)):
        if not any(y&x==y for y in M):M.append(x)
    return M
def countsets(H,M,R):
    signatures=[sum((1<<j)for j,x in enumerate(M)if x>>h&1)for h in range(H)]
    C=Counter(signatures);full=(1<<len(M))-1
    dp=[Counter()for _ in range(R+1)];dp[0][0]=1
    for sig,num in C.items():
        nxt=[Counter()for _ in range(R+1)]
        for d,A in enumerate(dp):
            for cover,cnt in A.items():
                nxt[d][cover]+=cnt
                for r in range(1,min(num,R-d)+1):
                    nxt[d+r][cover|sig]+=cnt*math.comb(num,r)
        dp=nxt
    return [d[full]for d in dp],signatures,len(C),sum(len(d)for d in dp)
if __name__=='__main__':
    k=int(sys.argv[1]);n=int(sys.argv[2]);w=json.load(open(sys.argv[3]));R=int(sys.argv[4]);H=k**(n-1)
    t=time.perf_counter();X=masks(w,k,n);M=minimal(x for A in X.values()for x in A)
    print('pairs',len(X),'minimal global reqs',len(M),'min mask',min(x.bit_count()for x in M),'max',max(x.bit_count()for x in M),flush=True)
    counts,S,classes,states=countsets(H,M,R)
    print('tail classes',classes,'DP states',states,'seconds',round(time.perf_counter()-t,4),flush=True)
    for r,c in enumerate(counts):print(r,'full',c,'of',math.comb(H,r),flush=True)
    if len(sys.argv)>5:
        lim=int(sys.argv[5]);full=(1<<len(M))-1
        # Seeded randomized sampling with necessity filter, for positive only.
        import random
        rng=random.Random(7110);out=set();tries=0
        while len(out)<min(counts[R],lim) and tries<20*lim:
            tries+=1;c=tuple(sorted(rng.sample(range(H),R)));cov=0
            for a in c:cov|=S[a]
            if cov==full:out.add(c)
        print('sample',len(out),'tries',tries,flush=True)
        json.dump(sorted(out),open(f'db-cycle-cutsets-{n}-{k}-{R}-sample.json','w'))
