from functools import lru_cache
from collections import defaultdict
from a50_marginal_index_join import walsh
def build_pair_solver(base,base_dim=3):
 @lru_cache(None)
 def solve(sig):
  n=len(sig);d=n.bit_length()-1
  if d<=base_dim:return tuple(sorted(set(tuple(zip(walsh(x),walsh(y))) for x,y in base(sig))))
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
     x,y=zip(*a);h=walsh(x)
     if all(v>=0 and v%n==0 for v in h) and all(v>=0 and v%n==0 for v in walsh(y)):out.add(tuple(a))
    a[-1]=None;return
   best=None;which=-1
   for j in range(d):
    if mask>>j&1:continue
    ids,ix=index(j,mask);cand=ix.get(tuple(a[u] for u in ids),())
    if not cand:return
    if best is None or len(cand)<len(best):best=cand;which=j
   j=which;fresh=[(i,u) for i,u in enumerate(slots[j]) if a[u] is None]
   for row in best:
    for i,u in fresh:a[u]=row[i]
    rec(mask|(1<<j))
   for i,u in fresh:a[u]=None
  rec(0);return tuple(sorted(out))
 return solve
