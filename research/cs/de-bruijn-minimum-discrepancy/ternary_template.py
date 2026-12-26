"""Recover a uniform 15-switch super-root from Cameron-Lyons' difference-array seeds."""
from ternary_superroot import F,orbit
from collections import defaultdict,deque
import sys,time
def make(n):
    ds=[(0,)*(n-1)+(2,), (0,)*(n-2)+(1,1), (0,)*(n-3)+(1,2,2), (0,)*(n-3)+(2,1,2)]
    def invdelta(d):
        s=[0]
        for a in d[1:]:s.append((s[-1]-a)%3)
        assert (s[-1]-s[0]-1)%3==d[0]
        return tuple(s)
    rows=[orbit(invdelta(d)) for d in ds]
    assert all(len(r)==3*n for r in rows)
    assert len(set(s for r in rows for s in r))==12*n
    switches={}
    def put(g,i,h,j,dx,dy):
        switches[g,i]=(h,j,dx,dy)
    for j in range(3):
        i=(j+1)*n-3
        put(0,i,3,i+1,(2+j)%3,(1+j)%3)
        put(2,i,0,i+1,(1+j)%3,j)
        put(3,i,2,i+1,j,(2+j)%3)
    put(0,n-2,1,n-1,0,1)
    put(0,3*n-1,1,3*n-1,2,1)
    put(1,n-2,0,n-1,1,0)
    put(1,n-1,2,n-1,1,2)
    put(1,3*n-2,0,0,1,2)
    put(2,n-2,1,n,2,1)
    depth={};p={}
    for g,r in enumerate(rows):
        endpoints=sorted(i for h,i in switches if h==g)
        for i,s in enumerate(r):
            next_i=min((j for j in endpoints if j>=i),default=endpoints[0])
            depth[s]=switches[g,next_i][2]
            h,j,*_=switches.get((g,i),(g,(i+1)%(3*n),0,0))
            p[s]=rows[h][j]
    for s,t in p.items():
        b=s[0];c=t[-1];a=depth[s];d=depth[t]
        assert s[1:]==t[:-1]
        assert (c==(b+1)%3 and a==d) or (c==a and d==(b+1)%3)
    assert len(set(p.values()))==len(p)
    x=rows[0][0];seen=set()
    while x not in seen:seen.add(x);x=p[x]
    assert len(seen)==12*n
    assert all(depth[(a,)*n]!=a for a in range(3))
    return p,depth,rows
if __name__=='__main__':
    for n in range(4,501):make(n)
    print('verified symbolic 15-switch pattern n=4..500')
