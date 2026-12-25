"""Reachability-equivalent supergraph saturation of each fixed 6-bit core.
Any added edges already contained in original transitive closure preserve
reachability, even after adjoining arbitrary extra pivot edges."""
from itertools import product
from pathlib import Path
from math import prod
from collections import deque
import sys
n=6;N=1<<n;ALL=(1<<N)-1
T=[sum(1<<x for x in range(N) if (x>>(p//2)&1)==p%2) for p in range(2*n)]
def graph(A):
 g=[0]*(2*n)
 for p,e in A:g[e]|=T[p]&T[e^1]
 return tuple(g)
def reach(g):
 D=[]
 for s in range(N):
  seen=1<<s;Q=deque([s])
  while Q:
   x=Q.popleft()
   for i in range(n):
    e=2*i+1-(x>>i&1);y=x^(1<<i)
    if g[e]>>x&1 and not seen>>y&1:seen|=1<<y;Q.append(y)
  D.append(seen)
 return tuple(D)
def count(g,R):
 cnt=[];paircnt=[];allow=[]
 for e in range(2*n):
  s=sum(1<<x for x in range(N) if x>>(e//2)&1==1-e%2 and R[x]>>(x^(1<<(e//2)))&1)
  allow.append(s)
  ps=[i for i in range(n) if i!=e//2];opts=set()
  for z in product(range(3),repeat=n-1):
   q=0
   for i,k in zip(ps,z):
    if k:q|=T[2*i+k-1]
   opts.add(q&T[e^1])
  opts.add(T[e^1])
  cnt.append(sum(1 for o in opts if (o&g[e])==g[e] and (o&s)==o))
  paircnt.append(3*(cnt[-1]-(s==T[e^1]))+1)
 return cnt,prod(cnt),tuple(allow),prod(paircnt)*730**2
for f in sys.argv[1:]:
 A=[tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()]
 g=graph(A);R=reach(g);c,Ngr,allowed,Nlift=count(g,R)
 print(f,'core rules',len(A),'counts',c,'distinct core supergraphs same reachability',Ngr,'distinct 7-bit graph lift family',Nlift,'saturation graph valid reach',reach(allowed)==R,flush=True)
 for p,e in A[:]:
  B=A.copy();B.remove((p,e))
  if reach(graph(B))==R:A=B
 g2=graph(A);c2,N2,allowed2,Nlift2=count(g2,R)
 print('greedy minimal core rules',len(A),'counts',c2,'distinct supergraphs',N2,'distinct seven graphs',Nlift2,flush=True)
 Path(f.replace('.rules','-reach-min.rules')).write_text(''.join(f'{p} {e}\n'for p,e in A))
