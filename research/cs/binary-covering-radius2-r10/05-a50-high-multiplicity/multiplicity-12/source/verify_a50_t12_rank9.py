from itertools import combinations_with_replacement,product
from collections import Counter,defaultdict
from functools import lru_cache
import numpy as np
import json,time
# Independent catalogue generation and coverage.
groups=set()
for col in combinations_with_replacement(range(4),12):
 weights=[sum((x&v).bit_count()%2 for x in col) for v in range(1,4)]
 if min(weights)<4 or any(w%2 for w in weights):continue
 c=Counter(col);groups.add((c[0],tuple(sorted((n for x,n in c.items() if x),reverse=True))))
expected={(z,gs,L) for z,gs in groups for L in product(range(z+1),*(range(s//2+1) for s in gs))}
def rank(v):
 span={0}
 for x in v:
  if x not in span:span|={z^x for z in span}
 return len(span).bit_length()-1
def options(k,g):
 # Independently derive from pair-count equality and centroid.
 out=[]
 for W in range(-16,17,2):
  if W%4!=(0 if g else 2):continue
  r=(W*W-2*(12-2*k)**2-46)//2
  if abs(r)<=59:out.append(r)
 return tuple(sorted(set(out)))
def signature(b,g):
 v=[0]
 for x in b:v += [w^x for w in v]
 return ((59,),)+tuple(options(min(x.bit_count(),12-x.bit_count()),(x&g).bit_count()%2) for x in v[1:])
def expand(x,j):return ((x>>j)<<(j+1))|(x&((1<<j)-1))
def compress(x,j):return ((x>>(j+1))<<j)|(x&((1<<j)-1))
@lru_cache(None)
def marg(h,j):return tuple(h[expand(x,j)]+h[expand(x,j)|(1<<j)] for x in range(len(h)//2))
@lru_cache(None)
def wmatrix(n):return np.array([[1-2*((x&u).bit_count()%2) for x in range(n)] for u in range(n)],dtype=np.int32)
@lru_cache(None)
def solve(sig):
 n=len(sig);d=n.bit_length()-1
 if d<=3:
  p=np.asarray(list(product(*sig)),dtype=np.int32).reshape((-1,n));h=p@wmatrix(n);h=h[np.all((h>=0)&(h%n==0),axis=1)]//n
  return tuple(map(tuple,h.tolist()))
 m=n//2;ls=[solve(tuple(sig[expand(i,j)] for i in range(m))) for j in range(d)]
 if any(not L for L in ls):return ()
 idx={}
 for j in range(1,d):
  q=defaultdict(list)
  for h in ls[j]:q[marg(h,0)].append(h)
  idx[j]=q
 result=set()
 for base in ls[0]:
  cand={j:idx[j][marg(base,j-1)] for j in range(1,d)}
  if any(not c for c in cand.values()):continue
  axes=sorted(cand,key=lambda j:len(cand[j]));chosen={}
  def rec(k):
   if k<len(axes):
    j=axes[k]
    for h in cand[j]:
     if any(marg(h,a-(a>j))!=marg(q,j-(j>a)) for a,q in chosen.items()):continue
     chosen[j]=h;rec(k+1);del chosen[j]
    return
   for root in range(base[0]+1):
    a=[root]+[None]*(m-1);ok=True
    # One fixed bit path computes each subcell. Explicitly verify every other edge.
    for u in range(1,m):
     j=u.bit_length()-1;a[u]=chosen[j+1][2*compress(u,j)]-a[u^(1<<j)]
     if not 0<=a[u]<=base[u]:ok=False;break
    if not ok:continue
    for j in range(d-1):
     for u in range(m):
      if a[u]+a[u^(1<<j)]!=chosen[j+1][2*compress(u,j)]:ok=False;break
     if not ok:break
    if not ok:continue
    h=tuple(v for i in range(m) for v in (a[i],base[i]-a[i]))
    v=np.asarray(h,dtype=np.int32)@wmatrix(n)
    if all(x in opts for x,opts in zip(v,sig)):result.add(h)
  rec(0)
 return tuple(sorted(result))
certs=json.load(open('a50-t12-rank9-certs.json'))+json.load(open('a50-t12-rank9-last-certs.json'))
seen=set();co=Counter();start=time.monotonic()
for c in certs:
 z=c['zero'];gs=tuple(c['groups']);L=tuple(c['gamma']);key=(z,gs,L)
 assert key in expected and key not in seen;seen.add(key)
 if c.get('parity'):
  assert all(s%2==0 for s in gs) and sum(L)%2;co['parity']+=1;continue
 b=c['basis'];assert rank(b+[4095])==len(b)+1
 col=[0]*z+[i for i,s in enumerate(gs,1) for _ in range(s)]
 g=0;p=0
 for size,l in zip((z,)+gs,L):
  g|=((1<<l)-1)<<p;p+=size
 for w in b:
  # Check each group has even subset, except zero group. Thus coordinate
  # relabeling and group complementation used for gamma normalization are harmless.
  assert all(sum((w>>j)&1 for j,x in enumerate(col) if x==i)%2==0 for i in range(1,4))
 s=signature(b,g);assert not solve(s),(key,b)
 co[len(b)]+=1
 if len(seen)%50==0:print('checked',len(seen),'cache',solve.cache_info().currsize,'seconds',time.monotonic()-start,flush=True)
assert seen==expected
print('PASS',len(seen),'all normalized classes',dict(co),'seconds',time.monotonic()-start,flush=True)
