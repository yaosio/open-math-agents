# Targeted near-coincident cluster extensions of the hardest base pair.
# Pre-filter exact hull-fan compatibility and root-split obstruction.
from compat_sat import *
from near_fan_dp import path
from pathlib import Path
import numpy as np
import os
p=Path(__file__).resolve().parent.parent
W=json.load(open(p/'witness9.json'))
H0=tuple(hull(W['0']));H1=tuple(hull(W['55198']))
def normalize(P):
 H=hull(P);return [P[i] for i in H]+[x for i,x in enumerate(P) if i not in H]
P0=normalize(W['0']);Q0=normalize(W['55198'])
def fanmask(P,a,rev=False):
 Z=path(P,a,())
 if rev:Z=Z[::-1]
 n=len(Z);C=[0]*n
 for i in range(n):
  for j in range(i+1,n):
   X,Y=P[Z[i]],P[Z[j]];z=orient(X,Y,P[a])
   if all(orient(X,Y,P[Z[k]])*z>0 for k in range(i+1,j)):C[i]|=1<<j
 return C
def fan_possible(P,Q):
 A=[fanmask(P,i) for i in range(3)];B=[fanmask(Q,i,r) for i in range(3) for r in (False,True)];n=len(P)-1
 for a in A:
  for b in B:
   C=[x&y for x,y in zip(a,b)]
   D=[[False]*n for _ in range(n)]
   for i in range(n-1):D[i][i+1]=True
   for l in range(2,n):
    for i in range(n-l):
     j=i+l
     if C[i]>>j&1:D[i][j]=any(D[i][k] and D[k][j] for k in range(i+1,j))
   if D[0][-1]:return True
 return False
def roottypes(P):
 S=set()
 for a in P[3:]:
  C=[]
  for i in range(3):
   b=P[(i+1)%3];c=P[(i+2)%3];z=orient(a,b,c)
   C.append(sum(orient(a,b,x)*z>0 and orient(b,c,x)*z>0 and orient(c,a,x)*z>0 for x in P[3:] if x!=a))
  assert sum(C)==len(P)-4
  S.add(tuple(sorted(C)))
 return S
def clone(P,i,k,seed):
 # k extra points in a tiny neighborhood of interior vertex i, all exact.
 rng=random.Random(seed);scale=10**8
 Q=[(x*scale,y*scale) for x,y in P];x,y=Q[i]
 for _ in range(k):
  for tries in range(10000):
   q=(x+rng.randrange(-3000,3001),y+rng.randrange(-3000,3001))
   if q not in Q and all(orient(a,b,q) for a,b in itertools.combinations(Q,2)):
    Q.append(q);break
  else:raise RuntimeError('order type generation')
 assert len(hull(Q))==3
 return Q
t=time.perf_counter()
for n in list(map(int,sys.argv[1:])) if len(sys.argv)>1 else [12,15,18]:
 A=[clone(P0,i,n-9,1000+n*17+i) for i in range(3,9)]
 B=[clone(Q0,j,n-9,2000+n*17+j) for j in range(3,9)]
 tests=hits=unk=fan=0;maxdt=0;crit=[]
 for i,P in enumerate(A):
  for j,Q in enumerate(B):
   if fan_possible(P,Q):fan+=1;continue
   root=not bool(roottypes(P)&roottypes(Q))
   # Both restrictions necessary for this pair. Confirm any UNSAT without them.
   ok,dt,st,model=sat_compat(P,Q,budget=30000,forbid_fan=True,forbid_root=root,local_faces=os.environ.get("LOCAL_FACES")=="1")
   tests+=1;maxdt=max(maxdt,dt)
   if ok is None:unk+=1;crit.append((i,j,dt))
   elif ok is False:
    full=sat_compat(P,Q,budget=200000,local_faces=os.environ.get("LOCAL_FACES")=="1")
    print('POSSIBLE COUNTEREXAMPLE',n,i,j,root,dt,'full',full[:3],flush=True)
    if full[0] is False:
     (p/'twin_counterexample.json').write_text(json.dumps({'P':P,'Q':Q}))
     raise SystemExit
    if full[0] is None:unk+=1
    else:hits+=1
   else:hits+=1
  if time.perf_counter()-t>100:break
 print('n',n,'fan',fan,'SAT tests',tests,'compatible',hits,'unknown',unk,'max solver time',maxdt,'elapsed',time.perf_counter()-t,flush=True)
 if time.perf_counter()-t>100:break
