"""Binary complement-register orbit joining (ordinary replay).
A direct constructive version of the known binary discrepancy theorem.
The Lean proof operates abstractly on the orbit partition, independently
of this implementation. Complexity O(2^n) time/storage; not a claim of
improvement over the published O(n)-memory streaming construction.
"""
from array import array
from collections import deque
from time import perf_counter
from sys import argv

def build(n):
    N=1<<n; mask=N-1; high=1<<(n-1)
    def F(x): return (x>>1)|(high if not x&1 else 0)
    oid=array('i',[-1])*N; orbits=[]
    for x in range(N):
        if oid[x]>=0: continue
        i=len(orbits); row=[]; y=x
        while oid[y]<0:
            oid[y]=i; row.append(y); y=F(y)
        assert y==x
        orbits.append(row)
    # root orbit contains 0 and all 1s.
    assert oid[0]==oid[mask]==0
    d=array('b',[-1])*len(orbits); d[0]=0
    p=array('I',(F(x) for x in range(N))); todo=deque([0]); joins=0
    while todo:
        i=todo.popleft()
        for u in orbits[i]:
            b=u^1; j=oid[b]
            if d[j]>=0: continue
            # Complement register orbit includes bitwise complement.
            a=u if u&1==d[i] else u^mask
            b=a^1
            assert oid[a]==i and oid[b]==j
            assert p[a]==F(a) and p[b]==F(b)
            p[a],p[b]=p[b],p[a]
            d[j]=1-d[i]; joins+=1; todo.append(j)
    assert joins==len(orbits)-1
    visited=bytearray(N); x=0; delta=0; lo=hi=0
    for _ in range(N):
        assert not visited[x]; visited[x]=1
        y=p[x]
        assert y>>0 in (F(x),F(x^1))
        w=x.bit_count()+d[oid[x]]
        wy=y.bit_count()+d[oid[y]]
        inc=1 if x&1==0 else -1
        assert 0<=w<=n and wy-w==inc
        delta+=inc; lo=min(lo,delta); hi=max(hi,delta); x=y
    assert x==0 and delta==0 and hi-lo==n and all(visited)
    return N,len(orbits),joins,hi-lo

if __name__=='__main__':
    for n in range(2,int(argv[1]) + 1 if len(argv)>1 else 19):
        t=perf_counter(); N,o,j,d=build(n)
        print(f'n={n:2d}: {N:8d} windows, {o:6d} orbits, {j:6d} joins, discrepancy {d}, {perf_counter()-t:.4f}s',flush=True)
