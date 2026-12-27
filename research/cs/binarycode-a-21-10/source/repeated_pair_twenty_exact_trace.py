# Exact relaxed integer DP for 20 distance-20 pairs, repeated agreement allowed.
from itertools import combinations_with_replacement,product
from collections import Counter
from functools import lru_cache
from pathlib import Path
from math import comb
import json
from itertools import combinations
ue=lambda n,k:comb(n,k) if 0<=k<=n else 0
# v_i are normalized odd singleton column sign patterns; group 0 unanimous.
V=[(-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1)]
@lru_cache(None)
def group(n,us,wmax):
 # Per group: total pair agreements c, odd-c column count o, U=sum d*u,
 # W=sum(d²+d*u). d signed mean count. Each column d ≡ c mod2.
 states={(0,0,0,0)}
 for _ in range(n):
  ns=set()
  for cc,o,U,W in states:
   for c in range(21-cc):
    u=us if c%2 else -us
    for d in range(-c,c+1,2):
     w=d*d+d*u
     if W+w<=wmax:ns.add((cc+c,o+c%2,U+d*u,W+w))
  states=ns
 return states
@lru_cache(None)
def trace_deltas(counts,L):
 # cost 2z²−z, delta/4 = z*dot. Exact DP over all column pairs; only at most L nonzero per dot type.
 dp=[set() for _ in range(L+1)];dp[0].add(0)
 for dot,count in zip((-3,-1,1,3),counts):
  for i in range(min(count,L)):
   nd=[x.copy() for x in dp]
   for cost in range(L+1):
    for z in range(-4,5):
     if not z:continue
     h=2*z*z-z
     if cost+h<=L:nd[cost+h].update(d+z*dot for d in dp[cost])
   dp=nd
 return dp[L]
for a,b,c in combinations_with_replacement(range(10,20,2),3):
 n11=(a+b-c)//2;n=[21-a-b+n11,n11,a-n11,b-n11]
 if min(n)<0:continue
 es=sum((d-10)//2 for d in (a,b,c));qs=sum(((d-10)//2)**2 for d in (a,b,c));wl=2*es-12;wh=4*qs-2*es-50
 if wl>wh:print((a,b,c),'moment excluded');continue
 # W contributions ≥−2 only at unanimous type, elsewhere ≥0. Total W≤wh.
 cap=wh+2*n[0]
 G=[group(n[i],sum(V[i]),cap) for i in range(4)]
 print((a,b,c),'n',n,'groupSizes',[len(g) for g in G],flush=True)
 # Process unanimous group first, then nonnegative groups, retaining only reachable W.
 states={(0,(),0,0)}
 for i in range(4):
  ns=set()
  byc=[[] for _ in range(21)]
  for cc,o,U,W in G[i]:byc[cc].append((o,U,W))
  for cc,os,U,W in states:
   for nc in range(21-cc):
    for o,u,w in byc[nc]:
     if W+w<=wh:ns.add((cc+nc,os+(o,),U+u,W+w))
  states=ns;print(' group',i,'states',len(states),flush=True)
 surv=Counter();checked=0;margin=10**9
 Hsq=3*21**2+2*sum((21-2*d)**2 for d in (a,b,c))
 for cc,os,U,W in states:
  if cc!=20 or W<wl:continue
  assert U%2==W%2==0;T=(60-U)//2;S=330-W//2+es;Q=730-W//2+qs;L=2*Q-S-1155
  if not (0<=L and S<=336 and 0<=T<=60):continue
  if S%2 and S>315 and 2*L<S-315:continue
  if S==336 and L<3:continue
  p1=S-100-es+sum(d==12 for d in (a,b,c));p2=sum(d==14 for d in (a,b,c));p3=sum(d==16 for d in (a,b,c));p4=sum(d==18 for d in (a,b,c));p5=20
  val=39130+72*p1+48*p2-200*p3-800*p4-1880*p5
  B=min(ue(21-q,3)+ue(q,2)*(21-q) for q in range(S%2,min(21,336-S)+1,2))
  if val<1330+8*max(0,B-19*L):continue
  Xsum=[sum((2*os[j]-n[j])*V[j][i] for j in range(4)) for i in range(3)];base=1326-(sum(v*v for v in Xsum)+Hsq)//2
  E=sum(os[j]*(n[j]-os[j]) for j in range(4));gap=base-4*L-8*min(L,E)-4*T;checked+=1;margin=min(margin,gap)
  if gap<=0:
   counts=Counter()
   vv=[tuple(x) for x in V]+[tuple(-x for x in v) for v in V];nn=list(os)+[n[i]-os[i] for i in range(4)]
   for i in range(8):
    counts[3]+=ue(nn[i],2)
    for j in range(i):counts[sum(a*b for a,b in zip(vv[i],vv[j]))]+=nn[i]*nn[j]
   if (4*T-base)%4==0 and (4*T-base)//4 in trace_deltas(tuple(counts[j] for j in (-3,-1,1,3)),L):surv[(tuple(os),U,W)]+=1
 print(' checked',checked,'survivors',len(surv),'minMargin',margin,'byOddCoordinates',sorted(Counter(sum(os) for os,U,W in surv).items()),flush=True)
 Path(f'a21-binary-code/experiments/repeated-aggregate-{a}-{b}-{c}.json').write_text(json.dumps(sorted(surv)))
