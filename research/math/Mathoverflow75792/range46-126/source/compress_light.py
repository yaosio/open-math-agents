"""Memory-light refutation DAG construction. The feasibility interval for each threshold split is obtained directly from already-proved upper thresholds. Estimate subproof cost using integers instead of copying full dependency maps at every candidate; build the shared closure once, largest value first."""
import json,sys,time,heapq,collections
sys.set_int_max_str_digits(0)
from functools import lru_cache
from range_shared import cheap as cheap_g
LO,HI=map(int,sys.argv[1:3]);FILE=sys.argv[3];mode=sys.argv[4] if len(sys.argv)>4 else 'g';K=2*HI-1;T=time.perf_counter();B=int(mode[1:]) if mode.startswith('p') else 0
x=json.load(open(FILE));E=x['E'];F={n:{int(p):e for p,e in f.items()} for n,f in x['factorizations']};M={int(n):k for n,k in x['max_false'].items()};del x
import re
MODS=[]
if B:MODS=[(27,B)]
elif mode.startswith('m'):MODS=[(int(m),int(b)) for m,b in re.findall(r'm(\d+)b(\d+)',mode)];assert MODS
TABLES=[]
for m,b in MODS:
 D=json.load(open(f'intcomplexity/periodic-{m}-{b}.json'));TABLES.append((m,b,D['small'],D['C']))
def cheap(n,k):
 if cheap_g(E,n,k):return True
 for m,b,S,C in TABLES:
  if k<b:
   if S[k][n%m]<n:return True
  else:
   q,j=divmod(k-b,3)
   if C[j][n%m]*3**q<n:return True
 return False
@lru_cache(None)
def baseline(n):
 l,h=0,K+1
 while h-l>1:
  a=(l+h)//2
  if cheap(n,a):l=a
  else:h=a
 return l
@lru_cache(None)
def splits(n):
 ds=[1]
 for p,e in reversed(list(F[n].items())):ds=[p**i*x for i in range(e+1) for x in ds]
 return [(x,n//x) for x in ds if 1<x<=n//x]
def cutoff(n,k):return next(c for c in range(2,k//2+1) if E[c]+E[k-c]<n)
calls=collections.Counter()
def options(u,v,k):
 U,V=baseline(u),baseline(v)
 l=max(0,k-1-max(V,M.get(v,-1)));h=min(k-1,max(U,M.get(u,-1)))
 assert l<=h,(u,v,k,l,h)
 if l<=min(h,U) and k-1-min(h,U)<=V:return [min(h,U)]
 C={l,h,(l+h)//2}
 if l<=U<=h:C.add(U)
 b=k-1-V
 if l<=b<=h:C.add(b)
 return sorted(C)
def select(u,v,k):
 opts=options(u,v,k);calls['pairs']+=1;calls['thresholds']+=len(opts)
 vls=[]
 for a in opts:
  b=k-a-1
  if not(cheap(u,a) or M.get(u,-1)>=a):continue
  if not(cheap(v,b) or M.get(v,-1)>=b):continue
  vls.append((cost(u,a)+cost(v,b),a))
 assert vls,(u,v,k,opts)
 return min(vls)
@lru_cache(None)
def cost(n,k):
 if cheap(n,k):return 0
 assert M.get(n,-1)>=k,(n,k)
 c=cutoff(n,k);return 1+sum(select(u,n-u,k)[0] for u in range(1,min(n,E[c-1]+1)))+sum(select(u,v,k)[0] for u,v in splits(n))
# Build only the actual certified rows, in descending numeric order. All children have smaller values, so each row is built once.
need={2**n:2*n-1 for n in range(LO,HI+1)};Q=[-n for n in need];heapq.heapify(Q);out=[]
while Q:
 n=-heapq.heappop(Q);k=need[n]
 if cheap(n,k):continue
 c=cutoff(n,k);A=[(u,n-u) for u in range(1,min(n,E[c-1]+1))];P=splits(n);direct=[]
 def enc(P):
  z=0
  for i,(u,v) in enumerate(P):
   a=select(u,v,k)[1];b=k-a-1;direct.extend([(u,a),(v,b)]);z+=a*1000**i
   for y,j in [(u,a),(v,b)]:
    if cheap(y,j):continue
    if y not in need:heapq.heappush(Q,-y);need[y]=j
    else:need[y]=max(need[y],j)
  return z
 add=enc(A);code=enc(P);out.append(dict(m=n,k=k,fs=list(F[n].items()),c=c,addCode=add,code=code,direct=direct))
 if len(out)%500==0:print('rows',len(out),'pending',len(Q),'cost cache',cost.cache_info().currsize,'sec',time.perf_counter()-T,flush=True)
out.sort(key=lambda r:r['m']);print('done rows',len(out),'primes',len({p for r in out for p,e in r['fs']}),'cost cache',cost.cache_info().currsize,'pairs',calls['pairs'],'thresholds',calls['thresholds'],'seconds',time.perf_counter()-T,flush=True);json.dump(out,open(f'intcomplexity/rows-light-{mode}-{LO}-{HI}.json','w'))
