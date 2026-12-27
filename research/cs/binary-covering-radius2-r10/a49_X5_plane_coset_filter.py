"""Disjoint rectangle-plane packing + capacity pruning across all 18/31 histograms."""
from collections import Counter
from itertools import combinations,product
from math import comb
import json,time
R=json.load(open('a49-X5-energy-plane-LP-rem.json'))
def cap(S,E,plane):
 if plane:return None
 if E<=110:return 23
 if E<=118:return 24
 return 26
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
   if x!=5:continue
   L=21 if E==98 else 23 if E==102 else 24 if E<=110 else 25
   cost[i]=(L-(17 if group[i]>=0 else 14))-sum(r[j]-3 for j in range(n)if j!=i and group[i]>=0 and group[j]==group[i])
   if cost[i]<0:return
  # For each doubled plane F, its size-five vertices partition by the
  # exterior B/T coset producing their unique fifth representation.
  # Each group of q has FOUR identical simple neighbors in another L-coset,
  # all of multiplicity >= 2,3,4,4 for q=1,2,3,4.
  lm=0
  for k,typ in enumerate(P):
   m=typ[1] # number of size5 vertices in this plane
   if not m:continue
   budget=min(cost[i]for i in range(n)if group[i]==k and r[i]==5)
   avail=[light, sum(v==3 for v in r),
     sum(v==4 and group[i]<0 for i,v in enumerate(r)),
     sum(v==5 and group[i]!=k for i,v in enumerate(r))]
   shapes={q:[a for a in product(range(5),repeat=4) if sum(a)==4 and all(a[j]==0 for j in range([0,1,2,2][q-1])) and sum(a[j]*j for j in range(4))<=budget]for q in range(1,5)}
   best=999
   def choose_groups(left,top,rem,used):
    nonlocal best
    if not left:best=min(best,used);return
    if used>=best:return
    for q in range(1,min(left,top)+1):
     for v in shapes[q]:
      if all(x<=y for x,y in zip(v,rem)):
       choose_groups(left-q,q,tuple(y-x for x,y in zip(v,rem)),used+q*v[0])
   choose_groups(m,m,tuple(avail),0)
   if best==999:return
   lm+=best
  if lm>light:return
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
json.dump(R,open('a49-X5-plane-coset-rem.json','w'))
