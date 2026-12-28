#!/usr/bin/env python3
from q384_parseval import *
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
for T,x,P in cases[1:]:
 A=values(T,x,0,True);B={p:values(T,x,p,False) for p in P};n=64//len(P);tot=6+(x!=-1);req=47616-144*384-2304*tot
 for a in A:
  if sum(a)!=140-2*tot:continue
  bs={p:[v for v in V if all(abs(t)<=u and (t-u)%2==0 for t,u in zip(v,a))] for p,V in B.items()}
  if any(not v for v in bs.values()):continue
  opts=[(p,v) for p in P for v in bs[p]];d=len(opts);U=len(P);idx=lambda j,z:d+j*U+z
  # pattern bits correspond to normalized D offsets with dimension 1 or2
  if U==2:pp={0:0,P[1]:1}
  else:pp={0:0,10:3,34:1,40:2} # evaluation on offsets1,2 (positions1,3); check below
  # derive from actual raw patterns: first 1-offset bit idx1, second idx3
  if U==4:pp={p:((p>>1)&1)|(((p>>3)&1)<<1) for p in P}
  assert set(pp.values())==set(range(U))
  overlaps=[(j,k,t) for j in range(6) for k in range(j,6) for t in range(U) if j!=k or t!=0]
  O=len(overlaps);E=10
  rows=[];lo=[];hi=[]
  def add(co,l,h=None):rows.append(co);lo.append(l);hi.append(l if h is None else h)
  def row(f):return [f(p,v) for p,v in opts]+[0]*(6*U+O+E)
  for p in P:add(row(lambda q,v:q==p),n-(p==0))
  for j in range(6):add(row(lambda p,v:v[j]**2),64*a[j]-a[j]**2)
  for p in P:
   for j in range(6):
    r=row(lambda q,v:v[j] if q==p else 0)
    for z in range(U):r[idx(j,z)]=-n*sg(pp[p],z)
    add(r,-a[j] if p==0 else 0)
  def tw(v,p,zero):
   g=[4*a-64*zero for a in v]
   return sum((-1 if p>>i&1 else 1)*sum(g[j]*g[Q.index(y^t)] for j,y in enumerate(Q) if (y^t) in Q) for i,t in enumerate(T))
  if x==-1:
   add(row(lambda p,v:tw(v,p,False)),req*64//24-tw(a,0,True))
  else:
   add(row(lambda p,v:tw(v,p,False)),(req-1152)*64//24-tw(a,0,True),(req+384)*64//24-tw(a,0,True))
  for i,(j,k,t) in enumerate(overlaps):
   r=row(lambda p,v:v[j]*v[k]*sg(pp[p],t))
   r[d+6*U+i]=-64*(2 if j==k else 1) # autocorrelation nonzero shift even
   add(r,-a[j]*a[k])
  from math import comb
  def weights(v):
   return [(sum(a)-sum(c*sg(l,16+y) for c,y in zip(v,Q)))//2 for l in range(32)]
  # Binary C-only code has integer Pless factorial moments.
  for k in range(1,11):
   mod=1<<(11-k)
   r=row(lambda p,v:sum(comb(w,k) for w in weights(v))%mod)
   r[d+6*U+O+k-1]=-mod
   value=sum(comb(w,k) for w in weights(a))%mod
   add(r,-value)
  l=np.zeros(d+6*U+O+E);h=np.r_[np.full(d,64),np.ones(6*U),[min(a[j],a[k])//(2 if j==k else 1) for j,k,t in overlaps],np.full(E,64)]

  r=milp(np.zeros(len(l)),integrality=np.ones(len(l)),bounds=Bounds(l,h),constraints=LinearConstraint(np.array(rows),lo,hi),options={'time_limit':20})
  print('case',T,x,'vars',len(l),'status',r.status,r.message,flush=True)
  if r.x is not None:
   z=np.rint(r.x).astype(int);print('replay',all(l<=sum(a*b for a,b in zip(v,z))<=h for v,l,h in zip(rows,lo,hi)),flush=True)
