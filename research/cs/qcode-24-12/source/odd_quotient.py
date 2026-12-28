#!/usr/bin/env python3
"""Exploratory small-quotient ILP for four odd stabilizer cubic classes.
No numerical infeasibility claimed as a proof.
"""
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix,csr_matrix
def dot(a,b):return (a&b).bit_count()%2
def build(m,q,tag):
 N=1<<m;M=2048//N
 types=[(x,w) for x in range(N) for w in range(10,25,2) if w%4==2*q[x]]
 i={(x,w):j for j,(x,w) in enumerate(types)}
 off=len(types);d=off+2*N
 low=np.zeros(d);high=np.full(d,np.inf);high[off:off+N]=2;high[off]=1;high[off+N:]=2;high[off+N]=1
 rows=[];lo=[];hi=[]
 def add(items,l,h=None):
  a={};
  for j,c in items:a[j]=a.get(j,0)+c
  rows.append(a);lo.append(l);hi.append(l if h is None else h)
 for x in range(N):
  W=[w for xx,w in types if xx==x]
  add([(i[x,w],1) for w in W],M-(x==0))
  # low-error syndrome m_x = e_x+e_{x+p}, m0=e_p; R transform
  add([(i[x,w],2*N*(w-16)*(w-20)) for w in W]+[(off+y,-512*(-1)**dot(x,y)) for y in range(N)],2048-2*N*320*(x==0))
  # weight1 syndrome m1_x<=m_x, weight polynomial W(w)=72-4w.
  add([(i[x,w],2*N*w) for w in W]+[(off+N+y,1024*(-1)**dot(x,y)) for y in range(N)],73728)
 for y in range(N):add([(off+N+y,1),(off+y,-1)],-np.inf,0)
 # QO slack; bound from both aggregate low error count and low word counts.
 Q=sum(q)*M;add([(i[x,w],16*(w in (12,24))+64*(w==10)) for x,w in types]+[(off,32)],0,496-Q)
 A=lil_matrix((len(rows),d))
 for r,row in enumerate(rows):
  for j,v in row.items():A[r,j]=v
 r=milp(np.zeros(d),integrality=np.ones(d),bounds=Bounds(low,high),constraints=LinearConstraint(csr_matrix(A),lo,hi),options={'time_limit':20})
 print(tag,'m',m,'Q',Q,'status',r.status,r.message,flush=True)
 if r.x is not None:
  y=np.rint(r.x).astype(int);print('replay',all(l-1e-8<=sum(y[j]*v for j,v in row.items())<=h+1e-8 for row,l,h in zip(rows,lo,hi)),'T',sum(y[i[x,w]] for x,w in types if w in (12,24)),'m0',y[off],'Mtotal',sum(y[off:off+N]),'weight1',sum(y[off+N:]),flush=True)
if __name__=='__main__':
 build(0,[0],'q0')
 build(3,[int(x==1) for x in range(8)],'q256')
 # q384 support positive in affine half l=1; quadratic rank4, weight6/16.
 build(5,[int(bool(x&16) and (((x&1)!=0 and (x&2)!=0)^((x&4)!=0 and (x&8)!=0))) for x in range(32)],'q384')
 build(6,[int((x&7==0)^(x>>3==0)) for x in range(64)],'q448 origin both1')
 build(6,[int((x&7==1)^(x>>3==1)) for x in range(64)],'q448 origin both0')
