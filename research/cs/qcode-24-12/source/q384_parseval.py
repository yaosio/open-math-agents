#!/usr/bin/env python3
"""Exact quotient occupancy solutions and Parseval constraints for Q384."""
from q384_patterns import *
from itertools import product
cases=[((0,1,2,7,11,15),-1,[0,33]),((1,1,2,2,7,7),-1,[0,10,34,40]),((1,1,2,4,8,14),1,[0,34])]
def values(T,x,pat,zero):
 ss=[sum((-1 if pat>>j&1 else 1)*sg(i,t) for j,t in enumerate(T)) for i in range(16)]
 assert all((10+v)%4==0 for v in ss)
 ds=choices(tuple((10+v)//4 for v in ss),zero)
 ans=set()
 order=sorted(range(16),key=lambda i:len(ds[i]),reverse=True);L=[];R=[];a=b=1
 for i in order:
  if a<=b:L.append(i);a*=len(ds[i])
  else:R.append(i);b*=len(ds[i])
 def sigs(ids):
  V=[(0,)*16]
  for i in ids:
   co=[sg(i,j) for j in range(16)]
   V=[tuple(v[j]+d*co[j] for j in range(16)) for v in V for d in ds[i]]
  return V
 from collections import defaultdict
 left=defaultdict(list)
 for v in sigs(L):left[tuple(v[z] for z in Z)].append(v)
 for v in sigs(R):
  key=tuple((4 if z==x else 0)-v[z] for z in Z)
  for u in left.get(key,[]):
   q=tuple((u[y]+v[y])//2+16*zero for y in Q)
   if zero and not all(0<=z<=64 for z in q):continue
   ans.add(q)
 return ans
if __name__=='__main__':
 for T,x,P in cases:
  A=values(T,x,0,True);B={p:values(T,x,p,False) for p in P};n=64//len(P)
  print('case',T,x,'counts',len(A),{p:len(v) for p,v in B.items()},flush=True)
  survived=[]
  for a in A:
   if sum(a)!=128-2*(x!=-1):continue
   bs={p:[v for v in V if all(abs(t)<=u and (t-u)%2==0 for t,u in zip(v,a))] for p,V in B.items()}
   if any(not v for v in bs.values()):continue
   targets=[64*u-u*u for u in a]
   counts={p:n-(p==0) for p in P}
   if any(not (sum(counts[p]*min(v[j]**2 for v in bs[p]) for p in P)<=targets[j]<=sum(counts[p]*max(v[j]**2 for v in bs[p]) for p in P)) for j in range(6)):continue
   target=sum(targets)
   S={0}
   for p in P:
    W={sum(z*z for z in v) for v in bs[p]}
    for _ in range(counts[p]):
     S={a+b for a in S for b in W if a+b<=target}
     if not S:break
    if not S:break
   if target in S:survived.append((a,{p:len(v) for p,v in bs.items()}))
  print('survived aggregate/per-coordinate bounds',len(survived),survived[:8],flush=True)
  # Exact rare-word geometry in normalized quotient/offset labels.
  if T[0]==0:vv=[(t,1 if i in (0,5) else 0) for i,t in enumerate(T)]
  elif T[-1]==7:vv=[(t, z) for t,z in zip(T,[0,1,0,2,0,3])]
  else:vv=[(t,1 if i in (1,5) else 0) for i,t in enumerate(T)]
  allv=[(y<<6)|z for y,z in vv]+([(16+x)<<6] if x!=-1 else [])
  tri=sum((allv[i]^allv[j])==allv[k] for i in range(len(allv)) for j in range(i+1,len(allv)) for k in range(j+1,len(allv)))
  pairW=sum(((allv[i]^allv[j])>>6)>=16 and (((allv[i]^allv[j])>>6)&15) in Q for i in range(len(allv)) for j in range(i+1,len(allv)))
  print('rare tri',tri,'TTW pair',pairW,'required cubic',47616-144*384-2304*len(allv),flush=True)
  def tw(v,p,zero):
   g=[4*a-64*zero for a in v]
   return sum((-1 if p>>i&1 else 1)*sum(g[j]*g[Q.index(y^t)] for j,y in enumerate(Q) if (y^t) in Q) for i,t in enumerate(T))
  for a,_ in survived:
   bs={p:[v for v in V if all(abs(t)<=u and (t-u)%2==0 for t,u in zip(v,a))] for p,V in B.items()}
   cmin=tw(a,0,True)+sum((n-(p==0))*min(tw(v,p,False) for v in bs[p]) for p in P)
   cmax=tw(a,0,True)+sum((n-(p==0))*max(tw(v,p,False) for v in bs[p]) for p in P)
   req=47616-144*384-2304*len(allv)
   print('TWW total min/max',cmin,cmax,'target TWW range times64', (req-3072*tri-1152*pairW)*64//24,(req-3072*tri+384*pairW)*64//24,flush=True)

