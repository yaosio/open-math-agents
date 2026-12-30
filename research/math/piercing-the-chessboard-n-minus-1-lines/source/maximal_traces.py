"""Dominance reduction: discard a trace contained in any other trace.
Replacement preserves every pierced cell and does not increase line count.
Central-intersection restriction is for minimal counterexamples only.
"""
from affine_traces import traces
import sys

def maximal(n):
    alltr,_,_,_=traces(n)
    center=sum(1<<(n*y+x) for y in range(1,n-1) for x in range(1,n-1))
    arr=sorted((x for x in alltr if x&center),key=int.bit_count,reverse=True)
    # For any superset, it must occur in each cell index list. Use the
    # rarest cell among retained larger traces.
    inv=[[] for _ in range(n*n)]
    maximal=[]
    for m in arr:
        cells=[i for i in range(n*n) if (m>>i)&1]
        pivot=min(cells,key=lambda i:len(inv[i]))
        if any(m&b==m for b in inv[pivot]):continue
        maximal.append(m)
        for i in cells:inv[i].append(m)
    # Independently check each removed trace using a superset witness.
    assert all(any(m&b==m for b in inv[min((i for i in range(n*n) if m>>i&1),key=lambda i:len(inv[i]))]) for m in arr)
    return len(arr),maximal
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
    k,m=maximal(n)
    print(n,k,len(m),'removed',k-len(m),flush=True)
