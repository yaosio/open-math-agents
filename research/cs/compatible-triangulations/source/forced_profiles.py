# Structured hull-exposure search, not arbitrary random triangulations.
from compat_sat import *
import math,random
from collections import defaultdict
from pathlib import Path
p=Path(__file__).resolve().parent.parent
rng=random.Random(917)
def gen(h,k,alloc,mode,seed):
 rng=random.Random(seed);R=1000000
 H=[(round(R*math.cos(2*math.pi*i/h)),round(R*math.sin(2*math.pi*i/h))) for i in range(h)]
 P=H[:]
 for a,count in enumerate(alloc):
  # place a local convex chain near hull corner or edge (slightly interior)
  if mode=='corner':
   x,y=H[a];px,py=H[(a-1)%h];nx,ny=H[(a+1)%h]
   # curve joining rays from corner towards adjacent vertices
   for j in range(count):
    t=(j+1)/(count+1)
    # inward quadratic curve: convex exposed chain near removed corner
    l=.028*(1-t)**2+.004;r=.028*t*t+.004
    q=(round(x+l*(px-x)+r*(nx-x)),round(y+l*(py-y)+r*(ny-y)))
    for _ in range(100):
     if q not in P and all(orient(u,v,q) for u,v in itertools.combinations(P,2)):break
     q=(q[0]+rng.randint(-2,2),q[1]+rng.randint(-2,2))
    P.append(q)
  else:
   x,y=H[a];X,Y=H[(a+1)%h]
   for j in range(count):
    t=.2+.6*(j+1)/(count+1);f=.012+.04*(t-.5)**2
    q=(round(((1-t)*x+t*X)*(1-f)),round(((1-t)*y+t*Y)*(1-f)))
    for _ in range(100):
     if q not in P and all(orient(u,v,q) for u,v in itertools.combinations(P,2)):break
     q=(q[0]+rng.randint(-2,2),q[1]+rng.randint(-2,2))
    P.append(q)
 assert len(P)==h+k and gp(P) and len(hull(P))==h
 return P
def profile(P):
 H=hull(P);n=len(P);h=len(H)
 s=[len(hull([p for j,p in enumerate(P) if j!=i]))-(h-1) for i in H]
 return tuple(s)
def hard(a,b):
 h=len(a);return min(sum(max(a[i],b[(j+r*i)%h]) for i in range(h)) for j in range(h) for r in (-1,1))
t=time.perf_counter()
for h,k in [(4,8),(5,10),(6,12),(8,12)]:
 A={}
 # Distinct structured allocation patterns, including highly concentrated,
 # spaced clusters, and balanced corners/edges.
 for ncl in [1,2,3,4,h]:
  if ncl>h:continue
  for inds in itertools.combinations(range(h),ncl):
   for mode in ('corner','edge'):
    d=[0]*h
    for j,i in enumerate(inds):d[i]=k//ncl+(j<k%ncl)
    P=gen(h,k,d,mode,hash((h,k,inds,mode))&0xffffffff)
    f=profile(P);A.setdefault(f,P)
 print('h,k',h,k,'profiles',len(A),'maxsum',max(map(sum,A)),flush=True)
 pairs=sorted([(hard(a,b),a,b) for a,b in itertools.combinations(A,2)],reverse=True)
 for v,a,b in pairs[:20]:
  P,Q=A[a],A[b]
  r=sat_compat(P,Q,budget=10000,forced_only=True)
  if r[0] is False:
   print('FORCED COUNTEREXAMPLE CANDIDATE',h,k,v,a,b,'time',r[1],flush=True)
   full=sat_compat(P,Q,budget=100000)
   print('full',full[:3],flush=True)
   if full[0] is False:
    (p/'forced_counterexample.json').write_text(json.dumps({'P':P,'Q':Q}));raise SystemExit
  elif r[0] is None:print('forced unknown',h,k,v,a,b,flush=True)
 print('top 20 forced SAT checked',len(pairs[:20]),'elapsed',time.perf_counter()-t,'max degree requirement',pairs[0][0] if pairs else 0,flush=True)
 if time.perf_counter()-t>60:break
