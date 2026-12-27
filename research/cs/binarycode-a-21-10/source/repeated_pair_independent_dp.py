# Independent min-cost signed-mean DP. A column with c pair agreements and
# signed mean d satisfies c>=|d| and c≡d (mod2). Extra opposite-mean pairs
# consume 2 agreements without changing d, sign parity, or moments.
# Thus track only minimum needed agreements, rather than all c allocations.
from itertools import combinations_with_replacement
from collections import Counter
from pathlib import Path
from math import comb
from functools import lru_cache
import json
V=[(-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1)]
@lru_cache(None)
def group(n,us,cap):
 states={(0,0,0):0}
 for _ in range(n):
  out={}
  for (o,U,W),cost in states.items():
   for d in range(-(20-cost),21-cost):
    u=us if d%2 else -us;w=d*d+d*u
    if W+w>cap:continue
    k=(o+(d%2),U+d*u,W+w);c=cost+abs(d)
    if c<out.get(k,21):out[k]=c
  states=out
 return states
for a,b,c in combinations_with_replacement(range(10,20,2),3):
 n11=(a+b-c)//2;n=[21-a-b+n11,n11,a-n11,b-n11]
 if min(n)<0:continue
 es=sum((d-10)//2 for d in (a,b,c));qs=sum(((d-10)//2)**2 for d in (a,b,c));wl=2*es-12;wh=4*qs-2*es-50
 if wl>wh:continue
 # Do not apply odd K2/K3 refinements, nor exact trace delta matching: only the
 # elementary S,L and universal trace lower bound; this is a looser audit.
 states={((),0,0):0}
 for i in range(4):
  g=group(n[i],sum(V[i]),wh+2*n[0]);out={}
  for (os,U,W),cost in states.items():
   for (no,u,w),nc in g.items():
    if cost+nc>20 or W+w>wh:continue
    key=(os+(no,),U+u,W+w);val=cost+nc
    if val<out.get(key,21):out[key]=val
  states=out
 Hsq=3*21**2+2*sum((21-2*d)**2 for d in (a,b,c));surv=[];checked=0
 for (os,U,W),cost in states.items():
  if W<wl or cost%2 or U%2 or W%2:continue
  T=(60-U)//2;S=330-W//2+es;Q=730-W//2+qs;L=2*Q-S-1155
  if not (0<=L and S<=336 and 0<=T<=60):continue
  Xsum=[sum((2*os[j]-n[j])*V[j][i] for j in range(4)) for i in range(3)]
  assert (sum(v*v for v in Xsum)+Hsq)%2==0
  base=1326-(sum(v*v for v in Xsum)+Hsq)//2
  E=sum(os[j]*(n[j]-os[j]) for j in range(4));checked+=1
  if 4*T>=base-4*L-8*min(L,E):surv.append((os,U,W))
 print((a,b,c),'checked',checked,'trace survivors',len(surv),flush=True)
 Path(f'a21-binary-code/experiments/repeated-independent-aggregate-{a}-{b}-{c}.json').write_text(json.dumps(sorted(surv)))
