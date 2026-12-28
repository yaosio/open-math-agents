"""Small independent exhaustive test of both graph criteria (not needed for proof)."""
from itertools import product, combinations_with_replacement
from time import perf_counter

def check(n, sorted_tuples):
    tuples=list(combinations_with_replacement(range(5), n)) if sorted_tuples else list(product(range(5), repeat=n))
    n2=n*n
    e=[(i,j) for i in range(n) for j in range(n)]
    pair_masks=[[sum(1<<k for k,(i,j) in enumerate(e) if x[i]<y[j]) for y in tuples] for x in tuples]
    cnt=0
    canonical=set()
    for mask in range(1<<n2):
        rows=[sum(1<<j for j,m in enumerate(ms) if m&mask==mask) for ms in pair_masks]
        def trans():
            for i,r in enumerate(rows):
                b=r
                while b:
                    l=b&-b; j=l.bit_length()-1;b-=l
                    if rows[j]&~r:return False
            return True
        t=trans()
        ir=all(not ((r>>i)&1) for i,r in enumerate(rows))
        edges=[p for k,p in enumerate(e) if mask>>k&1]
        if sorted_tuples:
            pred=all(any(i<=a and k<=l and b<=j for a,k in edges for l,b in edges) for i,j in edges)
            fast=all(any(i<=a and b<=a and b<=j for a,b in edges) for i,j in edges)
            assert pred==fast
            if fast and edges: canonical.add(tuple(rows))
        else:
            pred=all(any(a==i and k==l and b==j for a,k in edges for l,b in edges) for i,j in edges)
        assert t==pred,(n,sorted_tuples,mask,t,pred)
        assert (t and ir)==(pred and bool(edges)),(n,sorted_tuples,mask,ir)
        cnt+=t and ir
    print(f"n={n}, sorted={sorted_tuples}, graphs={1<<n2}, tuples={len(tuples)}, valid_graphs={cnt}, distinct_sorted_orders={len(canonical) if sorted_tuples else None}",flush=True)

if __name__=="__main__":
    t=perf_counter()
    for n in range(1,4):
        for s in [False,True]:check(n,s)
    print(f"elapsed={perf_counter()-t:.3f}s")
