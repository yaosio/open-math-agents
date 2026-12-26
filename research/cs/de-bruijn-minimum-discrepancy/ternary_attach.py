"""Attach all other ICR orbits to the recovered ternary super-root.
Uses only the greedy valid switch rule, no SAT or backtracking.
"""
from ternary_template import make
from ternary_superroot import F,orbit
from collections import deque
from itertools import product
import sys,time
def attach(n):
    p,d,rows=make(n);rootset=set(p)
    # Need a boundary parent state u with unmodified F edge. New partner v
    # has the same tail and first letter d[u]-1 so swapped edges remain valid.
    q=deque(p);attachments=0;root_attachments=0
    while q:
        u=q.popleft()
        if p[u]!=F(u):continue
        v=((d[u]-1)%3,)+u[1:]
        if v in p:continue
        R=orbit(v)
        assert all(t not in p for t in R), 'an orbit must be added as a unit'
        for t in R:
            p[t]=F(t);d[t]=(u[0]+1)%3;q.append(t)
        p[u],p[v]=p[v],p[u]
        attachments+=1
        root_attachments+=(u in rootset)
    N=3**n
    if len(p)!=N:
        miss=[s for s in product(range(3),repeat=n) if s not in p]
        print('FAIL',n,len(p),N,'root attachments',root_attachments,'first missing',miss[:2],flush=True)
        return
    # audit same number of distinct outputs, a single Hamilton cycle and every valid arc.
    assert len(set(p.values()))==N
    x=rows[0][0];seen=set();cnt=[0]*3;lo=[0]*3;hi=[0]*3
    pairs=[(0,1),(0,2),(1,2)]
    for _ in range(N):
        assert x not in seen;seen.add(x)
        y=p[x];b=x[0];c=y[-1]
        assert x[1:]==y[:-1]
        assert (c==(b+1)%3 and d[x]==d[y]) or (c==d[x] and d[y]==(b+1)%3)
        cnt[b]+=1
        for j,(a,b) in enumerate(pairs):
            z=cnt[a]-cnt[b];lo[j]=min(lo[j],z);hi[j]=max(hi[j],z)
        x=y
    assert x==rows[0][0]
    disc=max(h-l for h,l in zip(hi,lo))
    assert disc==n
    return N,attachments,root_attachments,disc
if __name__=='__main__':
    for n in range(4,int(sys.argv[1])+1):
        st=time.perf_counter();ans=attach(n)
        print(n,ans,'seconds',round(time.perf_counter()-st,4),flush=True)
