"""Exact Fourier-coordinate marginal joins: all shared entries indexed at once."""
from functools import lru_cache
from collections import defaultdict
def walsh(v):
 a=list(v);step=1
 while step<len(a):
  for b in range(0,len(a),2*step):
   for j in range(b,b+step):u=a[j];w=a[j+step];a[j]=u+w;a[j+step]=u-w
  step*=2
 return tuple(a)
def build_solver(base,base_dim=4):
 @lru_cache(None)
 def solve(sig):
  n=len(sig);d=n.bit_length()-1
  if d<=base_dim:return tuple(sorted(set(walsh(v) for v in base(sig))))
  # The jth marginal comprises exactly frequencies with bit j zero.
  slots=[tuple(u for u in range(n) if not (u>>j&1)) for j in range(d)]
  L=[solve(tuple(sig[u] for u in s)) for s in slots]
  if any(not l for l in L):return ()
  lookup={}
  def index(j,mask):
   if (j,mask) not in lookup:
    coords=tuple(i for i,u in enumerate(slots[j]) if ((~u)&mask))
    ids=tuple(slots[j][i] for i in coords);ix=defaultdict(list)
    for row in L[j]:ix[tuple(row[i] for i in coords)].append(row)
    lookup[j,mask]=ids,ix
   return lookup[j,mask]
  out=set();a=[None]*n
  def rec(mask):
   if mask==(1<<d)-1:
    for q in sig[-1]:
     a[-1]=q
     h=walsh(a)
     if all(x>=0 and x%n==0 for x in h):out.add(tuple(a))
    a[-1]=None;return
   best=None;which=-1
   for j in range(d):
    if mask>>j&1:continue
    ids,ix=index(j,mask);cand=ix.get(tuple(a[u] for u in ids),())
    if not cand:return
    if best is None or len(cand)<len(best):best=cand;which=j
   j=which
   # New positions are those whose only missing-axis among selected+new axes is j.
   fresh=[(i,u) for i,u in enumerate(slots[j]) if a[u] is None]
   for row in best:
    for i,u in fresh:a[u]=row[i]
    rec(mask|(1<<j))
   for i,u in fresh:a[u]=None
  rec(0);return tuple(sorted(out))
 return solve
def histograms(solve,sig):
 n=len(sig)
 return [tuple(x//n for x in walsh(a)) for a in solve(sig)]
if __name__=='__main__':
 from a50_t12_rank9_joins import sig,join,feasible
 import time,hashlib
 s=sig((3,12,48,192,768),0);t=time.monotonic();r=histograms(build_solver(feasible),s)
 print('index',len(r),hashlib.sha256(repr(sorted(r)).encode()).hexdigest(),time.monotonic()-t)
