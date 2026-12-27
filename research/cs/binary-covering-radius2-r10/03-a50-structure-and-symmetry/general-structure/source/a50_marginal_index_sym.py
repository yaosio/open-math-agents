from functools import lru_cache
from collections import defaultdict
from itertools import combinations
from a50_marginal_index_join import walsh
def swapmap(n,i,j):
 return tuple(x^(((1<<i)|(1<<j)) if ((x>>i)^(x>>j))&1 else 0) for x in range(n))
def move(row,p):return tuple(row[i] for i in p)
def orbit_reps(L,maps):
 pool=set(L);reps=[]
 while pool:
  v=min(pool);q=[v];seen={v}
  for a in q:
   for p in maps:
    b=move(a,p)
    if b not in seen:seen.add(b);q.append(b)
  assert seen<=pool
  pool-=seen;reps.append(v)
 return reps
def orbit_expand(L,maps):
 out=set(L);q=list(out)
 for a in q:
  for p in maps:
   b=move(a,p)
   if b not in out:out.add(b);q.append(b)
 return out
def build_solver_sym(base,base_dim=4):
 @lru_cache(None)
 def solve(sig):
  n=len(sig);d=n.bit_length()-1
  if d<=base_dim:return tuple(sorted(set(walsh(v) for v in base(sig))))
  slots=[tuple(u for u in range(n) if not (u>>j&1)) for j in range(d)]
  L=[solve(tuple(sig[u] for u in s)) for s in slots]
  if any(not l for l in L):return ()
  basej=min(range(d),key=lambda j:len(L[j]))
  # Only use explicitly checked exact swap symmetries fixing chosen base axis.
  fullmaps=[]
  for i,j in combinations([x for x in range(d) if x!=basej],2):
   p=swapmap(n,i,j)
   if move(sig,p)==sig:fullmaps.append(p)
  slotid={u:j for j,u in enumerate(slots[basej])}
  basemaps=[tuple(slotid[p[u]] for u in slots[basej]) for p in fullmaps]
  reps=orbit_reps(L[basej],basemaps) if basemaps else L[basej]
  lookup={}
  def index(j,mask):
   if (j,mask) not in lookup:
    coords=tuple(i for i,u in enumerate(slots[j]) if ((~u)&mask));ids=tuple(slots[j][i] for i in coords);ix=defaultdict(list)
    for row in L[j]:ix[tuple(row[i] for i in coords)].append(row)
    lookup[j,mask]=ids,ix
   return lookup[j,mask]
  out=set();a=[None]*n
  def rec(mask):
   if mask==(1<<d)-1:
    for q in sig[-1]:
     a[-1]=q;h=walsh(a)
     if all(x>=0 and x%n==0 for x in h):out.add(tuple(a))
    a[-1]=None;return
   best=None;which=-1
   for j in range(d):
    if mask>>j&1:continue
    ids,ix=index(j,mask);cand=ix.get(tuple(a[u] for u in ids),())
    if not cand:return
    if best is None or len(cand)<len(best):best=cand;which=j
   j=which;fresh=[(i,u)for i,u in enumerate(slots[j])if a[u] is None]
   for row in best:
    for i,u in fresh:a[u]=row[i]
    rec(mask|(1<<j))
   for i,u in fresh:a[u]=None
  for row in reps:
   for i,u in enumerate(slots[basej]):a[u]=row[i]
   rec(1<<basej)
  if fullmaps:out=orbit_expand(out,fullmaps)
  return tuple(sorted(out))
 return solve
if __name__=='__main__':
 import time,hashlib,sys
 from a50_t11_rank9_joins import sig,feasible
 from a50_marginal_index_join import build_solver
 n=int(sys.argv[1]);b=tuple(1<<i for i in range(n));s=sig(b,0)
 t=time.monotonic();solve=build_solver_sym(feasible);h=solve(s)
 print('symmetric indexed',n,len(h),hashlib.sha256(repr(h).encode()).hexdigest(),time.monotonic()-t,flush=True)
