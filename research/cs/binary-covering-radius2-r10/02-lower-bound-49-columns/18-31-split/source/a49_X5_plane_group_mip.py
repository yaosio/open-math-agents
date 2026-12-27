"""Disjoint rectangle-plane packing + capacity pruning across all 18/31 histograms."""
from collections import Counter
from itertools import combinations,product
from math import comb
import json,time
R=json.load(open('a49-X5-corrected-plane-LP-rem.json'))
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
certs=[]
import ast,functools
NP={ast.literal_eval(k):v for k,v in json.load(open("a49-X5-neighbor-local-profiles.json")).items()}
@functools.lru_cache(None)
def allowed(E,h,d,sh):
 h=list(h)
 base=19 if E==98 else 21
 h[3]-=1
 out=set()
 for s in product(range(11 if sh==0 else 5),repeat=4):
  if sum(s)!=(10 if sh==0 else 4) or any(a+b>c for a,b,c in zip(s,d,h)):continue
  cost=(14 if sh==0 else 17)+sum(j*s[j] for j in range(4))+d[3]
  if cost<=base:out.add(s)
 h[3]+=1
 for (EE,e,k),profiles in NP.items():
  if E!=EE or sh!=k:continue
  if e==25 and h[3]==1:continue # separately proved e25 forbidden with one size-five shift
  for H,s,dd in profiles:
   if tuple(dd)==d and all(a<=b for a,b in zip(H,h)):out.add(tuple(s))
 return out
W=[w for w in product(range(-2,3),repeat=3)if any(w)]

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
   cost[i]=(L-(17 if group[i]>=0 else 14))-sum(r[j]-4 for j in range(n)if j!=i and group[i]>=0 and group[j]==group[i])
   if cost[i]<0:return
  # Only simple edges remain, and vertices of residual degree0 cannot be incident.
  adj=[{j for j in range(n)if j!=i and d[i]>0 and d[j]>0 and (group[i]<0 or group[j]!=group[i])}for i in range(n)]
  # A neighbor must have enough residual high budget on its end too.
  for i in range(n):
   adj[i]={j for j in adj[i]if (cost[i] is None or cost[i]>=r[j]-2)and(cost[j] is None or cost[j]>=r[i]-2)}
  # local allowed simple neighbor multisets; restrict by available heavy targets
  patterns={}
  for i,x in enumerate(r):
   if x!=5:continue
   dble=tuple(sum(group[i]>=0 and group[i]==group[j] and i!=j and r[j]==v for j in range(n))for v in (2,3,4,5))
   p=allowed(E,tuple(h[:4]),dble,int(group[i]>=0))
   av=[light]+[sum(r[j]==v for j in adj[i])for v in (3,4,5)]
   p={s for s in p if all(a<=b for a,b in zip(s,av))}
   if not p:return
   patterns[i]=p
  if sum(min(s[0]for s in p)for p in patterns.values())>light:return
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
  for i,p in patterns.items():
   for w in W:
    rhs=max(sum(a*b for a,b in zip(w,s[1:]))for s in p)
    row=[w[r[j if i==k else k]-3] if i==j or i==k else 0 for j,k in edges]
    if any(row):A.append(row);b.append(rhs)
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
  # Integer screening only; infeasible MIP is not accepted as proof.
  # Allowed local pattern one-hot variables per size-five vertex.
  nE=len(edges);extra=[]
  for i,p in patterns.items():
   for q in sorted(p):extra.append((i,q))
  N=nE+len(extra)
  constraints=[];lo=[];hi=[]
  for row,rhs in zip(A,b):constraints.append(list(row)+[0]*len(extra));lo.append(-np.inf);hi.append(rhs)
  constraints.append([1]*nE+[0]*len(extra));lo.append(need);hi.append(np.inf)
  for i,p in patterns.items():
   constraints.append([0]*nE+[int(j==i)for j,q in extra]);lo.append(1);hi.append(1)
   for k in range(3):
    row=[int(i in e and r[e[1]if e[0]==i else e[0]]==k+3)for e in edges]+[-q[k+1]if j==i else 0 for j,q in extra]
    constraints.append(row);lo.append(0);hi.append(0)
  # Try partitions of size-five vertices by equal exterior coset.
  def partitions(n,m=1):
   if n==0:yield ()
   for x in range(m,n+1):
    for tail in partitions(n-x,x):yield (x,)+tail
  blocks=[[i for i in range(n)if group[i]==j and r[i]==5]for j in range(len(P))]
  parts=[list(partitions(len(v)))for v in blocks]
  emap={e:i for i,e in enumerate(edges)}
  def eid(i,j):return emap.get((min(i,j),max(i,j)))
  anyok=False;allbad=True
  for spec in product(*parts):
   rows=[list(x)for x in constraints];ll=lo.copy();hh=hi.copy()
   ok=True
   for F,part in zip(blocks,spec):
    groups=[];offset=0
    for q in part:
     G=F[offset:offset+q];offset+=q;groups.append(G)
     rep=G[0]
     if q>=2:
      row=[0]*N
      for j in range(n):
       if j==rep:continue
       k=eid(rep,j)
       if k is not None:
        if r[j]<[2,3,4,4][q-1]:
         rr=[0]*N;rr[k]=1;rows.append(rr);ll.append(0);hh.append(0)
        else:row[k]=1
      rows.append(row);ll.append(4);hh.append(4)
     for i in G[1:]:
      for j in range(n):
       if j in G:continue
       a=eid(rep,j);b2=eid(i,j)
       if a is None and b2 is None:continue
       row=[0]*N
       if a is not None:row[a]+=1
       if b2 is not None:row[b2]-=1
       rows.append(row);ll.append(0);hh.append(0)
    for j in range(n):
     row=[0]*N
     for G in groups:
      if G[0]==j:continue
      a=eid(G[0],j)
      if a is not None:row[a]+=1
     if any(row):rows.append(row);ll.append(0);hh.append(1)
   result=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),np.ones(N)),constraints=LinearConstraint(np.array(rows),ll,hh),options={'time_limit':1})
   if result.status!=2:
    allbad=False;break
  if allbad:stat['mip_unsat']+=1;return
  surv.append(P)
 def rec(rem,P,start):
  test(P)
  for j in range(start,len(types)):
   t=types[j]
   if all(a>=b for a,b in zip(rem,t)):rec(tuple(a-b for a,b in zip(rem,t)),P+[t],j)
 rec(counts,[],0)
 return surv,candidates,stat
for s,H in R.items():
 start=time.monotonic();rem=[];packcount=0;elim=[]
 for h in H:
  P,n,stats=solve(int(s),h);packcount+=n
  if not P:print('SCREEN',s,h,stats,flush=True)
  if P:rem.append(h)
  else:elim.append(h)
 print(s,len(H),'->',len(rem),'packing tests',packcount,'secs',round(time.monotonic()-start,4),'excluded r6',sum(h[4]>0 for h in elim),flush=True)
 R[s]=rem
json.dump(R,open('a49-X5-plane-group-mip-rem.json','w'));json.dump(certs,open('a49-X5-plane-group-mip-certs.json','w'));print('exact dual certificates',len(certs))
