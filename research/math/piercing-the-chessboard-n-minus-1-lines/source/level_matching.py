"""Two-direction projection vertex-cover bound (exact combinatorial matching).
Vertices are distinct values of integer forms U,V, every board center an edge.
Matching is verified against a Konig vertex cover from alternating reachability.
"""
from collections import deque
from math import gcd
import sys

def match(n,a,b,c,d):
    assert a*d-b*c and gcd(a,b)==gcd(c,d)==1
    ul=sorted({a*x+b*y for x in range(n) for y in range(n)})
    vl=sorted({c*x+d*y for x in range(n) for y in range(n)})
    ui={u:i for i,u in enumerate(ul)};vi={v:i for i,v in enumerate(vl)}
    adj=[[] for _ in ul]
    for x in range(n):
        for y in range(n):adj[ui[a*x+b*y]].append(vi[c*x+d*y])
    U=[-1]*len(ul);V=[-1]*len(vl)
    sys.setrecursionlimit(max(2000,len(U)+100))
    while True:
        found=False
        for start in range(len(U)):
            if U[start]!=-1:continue
            seen=set()
            def aug(i):
                if i in seen:return False
                seen.add(i)
                for j in adj[i]:
                    if V[j]<0 or aug(V[j]):
                        U[i]=j;V[j]=i;return True
                return False
            found|=aug(start)
        if not found:break
    reachU={i for i in range(len(U)) if U[i]<0};reachV=set();Q=deque(reachU)
    while Q:
        i=Q.popleft()
        for j in adj[i]:
            if j==U[i] or j in reachV:continue
            reachV.add(j)
            assert V[j]>=0
            if V[j] not in reachU: reachU.add(V[j]);Q.append(V[j])
    coverU=set(range(len(U)))-reachU
    assert all(i in coverU or j in reachV for i,L in enumerate(adj) for j in L)
    count=sum(j>=0 for j in U)
    assert count==len(coverU)+len(reachV)
    assert len({j for j in U if j>=0})==count and all(j<0 or j in adj[i] for i,j in enumerate(U))
    return count,len(ul),len(vl)

if __name__=='__main__':
 for f in [(1,1,1,-1),(1,2,1,-2),(1,2,2,-1),(1,3,1,-3),(1,3,3,-1),(2,3,2,-3),(2,3,3,-2),(1,2,2,1),(1,3,3,1)]:
  print(f)
  for n in [8,12,20,40]:
    m,u,v=match(n,*f)
    k=max(abs(f[0])+abs(f[1]),abs(f[2])+abs(f[3]))
    print(n,m,(u,v),'bound',(m+k-1)//k,'deficit',k*n-m,flush=True)
