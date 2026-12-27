"""Disjoint rectangle-plane packing + capacity pruning across all 18/31 histograms."""
from collections import Counter
from itertools import combinations,product
from math import comb
import json,time
R=json.load(open('a49-X5-plane-group-verified-rem.json'))
import numpy as np
from scipy.optimize import linprog
certs=[]
def cap(S,E,plane):
 if E<=98:return None if plane else (24 if S==30 else 26)
 if E<=106:return 24
 if E<=110:return 25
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
   if x!=5:continue
   L=21 if E==98 else 23 if E==102 else 24 if E<=122 or h[3]==1 else 25
   if group[i]>=0:L=min(L,19 if E==98 else 21 if E==102 else 22 if E<=110 else 23)
   cost[i]=(L-(17 if group[i]>=0 else 14))-sum(r[j]-4 for j in range(n)if j!=i and group[i]>=0 and group[j]==group[i])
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
  # Exact rational dual certificate for maximum possible remaining simple-edge count.
  edges=[(i,j)for i in range(n)for j in adj[i]if i<j]
  need=(sum(d)-light+1)//2
  if need<=0:surv.append(P);return
  A=[];b=[]
  for i in range(n):
   A.append([int(i in e)for e in edges]);b.append(d[i])
  for i in range(n):
   if cost[i] is not None:
    A.append([r[j if i==k else k]-2 if i==j or i==k else 0 for j,k in edges]);b.append(cost[i])
  for i in range(len(edges)):A.append([int(j==i)for j in range(len(edges))]);b.append(1)
  if not edges:
   certs.append({'S':S,'h':h,'P':P,'empty':True,'need':need});return
  a=np.asarray(A,dtype=float);bb=np.asarray(b,dtype=float)
  lp=linprog(bb,A_ub=-a.T,b_ub=-np.ones(len(edges)),bounds=(0,None),method='highs')
  if lp.success and lp.fun<need-1e-8:
   for scale in [1000,100000,10000000]:
    v=[max(0,int(np.ceil(y*scale-1e-7)))for y in lp.x]
    # Round-off might lose a unit; repair with the individual edge capacity row.
    for j in range(len(edges)):
     price=sum(w*row[j]for w,row in zip(v,A))
     v[len(A)-len(edges)+j]+=max(0,scale-price)
    rhs=sum(w*z for w,z in zip(v,b))
    if rhs<need*scale:
     assert all(sum(w*row[j]for w,row in zip(v,A))>=scale for j in range(len(edges)))
     certs.append({'S':S,'h':h,'P':P,'need':need,'scale':scale,'dual':v,'edges':edges,'rhs':rhs,'A':A,'b':b});return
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
json.dump(R,open('a49-X5-rank3-plane-LP-rem.json','w'));json.dump(certs,open('a49-X5-rank3-plane-LP-certs.json','w'));print('exact dual certificates',len(certs))
