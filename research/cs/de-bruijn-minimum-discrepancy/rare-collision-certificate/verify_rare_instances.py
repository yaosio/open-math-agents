"""Independent direct word enumeration; no cone or run-pattern logic."""
from collections import defaultdict,Counter
from itertools import product
from time import monotonic
import sys
def canon(d):return min(d[i:]+d[:i]for i in range(len(d)))
def key(w):return canon(((w[-1]-w[0]-1)%5,)+tuple((a-b)%5 for a,b in zip(w,w[1:])))
def Free(w):
 seen=0;witness=0
 for x in w:
  if seen>>((x-2)%5)&1:witness|=1<<((x-1)%5)
  seen|=1<<x
 return (seen|witness)==31
def mean_phase(w):
 N=len(w);p=(-sum(w))%N
 # increment register: rotation by r increases sum by r.
 for r in [p]:
  a=w[r:]+tuple(x+1 for x in w[:r])
  q=1-sum(a)//N
  assert sum(a)%N==0
  return tuple((x+q)%5 for x in a)
def run(N):
 t=monotonic();seen=set();helpers=defaultdict(set);sourceopts=defaultdict(set)
 for w in product(range(3),repeat=N):
  v=mean_phase(w)
  if v in seen:continue
  seen.add(v)
  k=key(v)
  assert not Free(v)
  sourceopts[k]
  for b in set(range(5))-set(v[1:]):
   u=(b,)+v[1:]
   if Free(u):
    h=key(u);helpers[h].add(k);sourceopts[k].add(h)
 shares={h:K for h,K in helpers.items()if len(K)>1}
 counts=Counter(map(len,shares.values()))
 maxnz=max((sum(d!=0 for d in k)for K in shares.values()for k in K),default=0)
 print(N,len(sourceopts),len(shares),counts,'missing',sum(not e for e in sourceopts.values()),'max source nonzero',maxnz,'seconds',round(monotonic()-t,3),flush=True)
 assert maxnz<=10
for N in map(int,sys.argv[1:]):run(N)
