"""Enumerate only hitting sets using disjoint witness branching.
At a partial set, pick an uncovered required mask. Every completion has a
first selected element in that mask. Branch on that first element and exclude
all earlier elements, so proofs are disjoint. Greedy disjoint uncovered masks
give a safe cardinality lower bound. Cross-check against signature DP counts."""
import itertools,math,json,time,sys
from db_cycle_cutsets_dp import *
def enumerate_sets(H,M,R):
    allmask=(1<<H)-1;full=(1<<len(M))-1
    S=[sum(1<<j for j,x in enumerate(M)if x>>h&1)for h in range(H)]
    out=[];nodes=pruned=0
    def dfs(chosen,allow,cov,d):
        nonlocal nodes,pruned;nodes+=1
        if d<0 or allow.bit_count()<d:pruned+=1;return
        if cov==full:
            use=[j for j in range(H)if allow>>j&1]
            base=[j for j in range(H)if chosen>>j&1]
            for tail in itertools.combinations(use,d):out.append(tuple(sorted(base+list(tail))))
            return
        if d==0:pruned+=1;return
        missing=[M[i]&allow for i in range(len(M))if not(cov>>i&1)]
        if not all(missing):pruned+=1;return
        missing.sort(key=int.bit_count)
        union=0;lb=0
        for x in missing:
            if not union&x:lb+=1;union|=x
        if lb>d:pruned+=1;return
        if max((S[j]&~cov).bit_count()for j in range(H)if allow>>j&1)*d < (full^cov).bit_count():
            pruned+=1;return
        x=missing[0]
        while x:
            b=x&-x;x^=b;h=b.bit_length()-1;allow^=b
            dfs(chosen|b,allow,cov|S[h],d-1)
    dfs(0,allmask,0,R)
    assert len(out)==len(set(out))
    return out,nodes,pruned
if __name__=='__main__':
    k=int(sys.argv[1]);n=int(sys.argv[2]);w=json.load(open(sys.argv[3]));R=int(sys.argv[4]);H=k**(n-1)
    t=time.perf_counter();X=masks(w,k,n);M=minimal(x for A in X.values()for x in A)
    counts,_,_,_=countsets(H,M,R)
    out,nodes,pruned=enumerate_sets(H,M,R);assert len(out)==counts[R]
    print('required masks',len(M),'sets',len(out),'out of',math.comb(H,R),'nodes',nodes,'pruned',pruned,'time',round(time.perf_counter()-t,4),flush=True)
    json.dump(out,open(f'db-cycle-cutsets-{n}-{k}-{R}.json','w'))
