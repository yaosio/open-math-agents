"""Disjoint rectangle-plane packing + capacity pruning across all 18/31 histograms."""
from collections import Counter
from itertools import combinations,product
from math import comb
import json,time
R=json.load(open('a49-general-plane-LP-rem.json'))
def cap(S,E,plane):
 if E<=98:return None if plane else (24 if S==30 else 26)
 if E<=106:return None if plane else 24
 if E<=110:return None if plane else 25
 return 26 if plane else 29
def solve(S,h):
 E=sum((i+1)**2*c for i,c in enumerate(h))
 r=sorted([i+2 for i,c in enumerate(h)for _ in range(c)if i],reverse=True)
 n=len(r);D=[comb(v,2)for v in r];light=h[0]
 types=[p for p in product(range(5),repeat=3)if sum(p)==4] # 4/5/6 counts
 counts=tuple(r.count(v)for v in [4,5,6])
 candidates=0;surv=[];stat=Counter()
 def test(P):
  nonlocal candidates
  candidates+=1
  group=[-1]*n;used=set()
  for j,t in enumerate(P):
   for v,k in zip([4,5,6],t):
    for i in [i for i,x in enumerate(r)if x==v and i not in used][:k]:group[i]=j;used.add(i)
  d=[D[i]-(6 if group[i]>=0 else 0)for i in range(n)]
  if min(d)<0:return
  cost=[None]*n
  for i,x in enumerate(r):
   if x!=6:continue
   L=cap(S,E,group[i]>=0)
   if L is None:return
   cost[i]=L-20-sum(r[j]-3 for j in range(n)if j!=i and group[i]>=0 and group[j]==group[i])
   if cost[i]<0:return
  # Only simple edges remain, and vertices of residual degree0 cannot be incident.
  adj=[{j for j in range(n)if j!=i and d[i]>0 and d[j]>0 and (group[i]<0 or group[j]!=group[i])}for i in range(n)]
  # A neighbor must have enough residual high budget on its end too.
  for i in range(n):
   adj[i]={j for j in adj[i]if (cost[i] is None or cost[i]>=r[j]-2)and(cost[j] is None or cost[j]>=r[i]-2)}
  def bound(i,A):
   v=adj[i]&A
   if cost[i] is None:return min(d[i],len(v))
   z=cost[i];k=0
   for c in sorted(r[j]-2 for j in v):
    if z<c:break
    z-=c;k+=1
   return min(d[i],k)
  V=set(range(n));high=[bound(i,V)for i in V]
  if sum(d[i]-high[i]for i in V)>light:return
  # top k high residual degree, weight; and size6 group, each necessary cut capacity.
  orders=[sorted(V,key=lambda i:d[i],reverse=True), sorted(V,key=lambda i:r[i],reverse=True), sorted(V,key=lambda i:d[i]-high[i],reverse=True)]
  for order in orders:
   for k in range(1,n):
    A=set(order[:k]);B=V-A
    # Stubs from A can consume internal and external edges, at most light remaining.
    internal=min(sum(bound(i,A)for i in A)//2,sum(len(adj[i]&A)for i in A)//2)
    outside=min(sum(bound(i,B)for i in A),sum(bound(i,A)for i in B))
    if sum(d[i]for i in A)>2*internal+outside+light:return
  surv.append(P)
 def rec(rem,P,start):
  test(P)
  for j in range(start,len(types)):
   t=types[j]
   if all(a>=b for a,b in zip(rem,t)):rec(tuple(a-b for a,b in zip(rem,t)),P+[t],j)
 rec(counts,[],0)
 return surv,candidates
for s,H in R.items():
 start=time.monotonic();rem=[];packcount=0;elim=[]
 for h in H:
  P,n=solve(int(s),h);packcount+=n
  if P:rem.append(h)
  else:elim.append(h)
 print(s,len(H),'->',len(rem),'packing tests',packcount,'secs',round(time.monotonic()-start,4),'excluded r6',sum(h[4]>0 for h in elim),flush=True)
 R[s]=rem
json.dump(R,open('a49-general-plane-pack-v2-rem.json','w'))
