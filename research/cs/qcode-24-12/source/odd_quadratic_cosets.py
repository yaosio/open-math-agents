#!/usr/bin/env python3
"""Exploratory full low-order coset enumerator ILP. No floating infeasibility proof."""
import numpy as np
from math import comb
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix,csr_matrix
def dot(a,b):return (a&b).bit_count()%2
def K(j,w,n=24):return sum((-1)**h*3**(j-h)*comb(w,h)*comb(n-w,j-h) for h in range(max(0,j-(n-w)),min(j,w)+1))
def build(m,q,tag,rho):
 N=1<<m;M=2048//N;D=2*N
 # high bit identifies parity p=1.
 types=[(x,w) for x in range(D) for w in range(9,25) if (w%2==int(x>=N)) and (x>=N or w%4==2*q[x])]
 i={(x,w):j for j,(x,w) in enumerate(types)}
 off=len(types);d=off+4*D+N
 ix=lambda y,j:off+4*y+j-1
 low=np.zeros(d);high=np.full(d,np.inf);high[off+4*D:]=2
 for y in range(D):
  for j,u in enumerate((1,1,24,414),1):high[ix(y,j)]=u if y else 0
 rows=[];lo=[];hi=[]
 def add(items,l,h=None):
  a={}
  for j,c in items:a[j]=a.get(j,0)+c
  rows.append(a);lo.append(l);hi.append(l if h is None else h)
 for x in range(D):
  W=[w for xx,w in types if xx==x]
  add([(i[x,w],1) for w in W],M-(x==0))
  for j in range(1,5):
   add([(i[x,w],K(j,w)) for w in W]+[(ix(y,j),-M*(-1)**dot(x,y)) for y in range(D)],-K(j,0)*(x==0))
  # q_odd restricted to D cosets is quadratic with common polar rank rho.
 step=1<<(10-m-rho//2)
 for x in range(N,D):
  a=off+4*D+x-N
  add([(i[x,w],1) for xx,w in types if xx==x and w%4==3]+[(a,-step)],M//2-step)
 # q256 exact third-moment restriction and q384/448 shadow min >=3.
 add([(ix(N,1),1),(ix(N,2),1)],0)
 if sum(q)*M==256:add([(i[x,w],1) for x,w in types if w in (12,24)],14,15)
 for y in range(1,D):
  add([(ix(y,1),1),(ix(y,2),1)],0,1)
  add([(ix(y,1),24),(ix(y,3),1)],0,24)
  add([(ix(y,1),140),(ix(y,2),74),(ix(y,3),9),(ix(y,4),3)],509,1278)
 # count total slack exactly from QO polynomial
 Q=sum(q)*M
 add([(i[x,w],(386+41*K(1,w)+19*K(2,w)+3*K(3,w)+K(4,w)-128*(w%2)-4*(-1)**w*(K(1,w)+K(2,w))-512*(w%4==2))//512) for x,w in types]+[(ix(N,1),32),(ix(N,2),32)],496-Q)
 A=lil_matrix((len(rows),d))
 for r,row in enumerate(rows):
  for j,v in row.items():A[r,j]=v
 print(tag,'m',m,'Q',Q,'vars',d,'rows',len(rows),flush=True)
 r=milp(np.zeros(d),integrality=np.ones(d),bounds=Bounds(low,high),constraints=LinearConstraint(csr_matrix(A),lo,hi),options={'time_limit':12})
 print(tag,'status',r.status,r.message,flush=True)
 if r.x is not None:
  y=np.rint(r.x).astype(int);print('replay',all(l-1e-8<=sum(y[j]*v for j,v in row.items())<=h+1e-8 for row,l,h in zip(rows,lo,hi)),'T',sum(y[i[x,w]] for x,w in types if w in (12,24)),'shadow1/2',y[ix(N,1)]+y[ix(N,2)],'global',[(w,sum(y[i[x,ww]] for x,ww in types if ww==w)) for w in range(9,25)],flush=True)
if __name__=='__main__':
 import sys
 case=sys.argv[1];rho=int(sys.argv[2])
 if case=='0':build(0,[0],'q0',rho)
 if case=='256':build(3,[int(x==1) for x in range(8)],'q256',rho)
 if case=='384':build(5,[int(bool(x&16) and (((x&1)!=0 and (x&2)!=0)^((x&4)!=0 and (x&8)!=0))) for x in range(32)],'q384',rho)
 if case=='448':build(6,[int((x&7==1)^(x>>3==1)) for x in range(64)],'q448 origin both0',rho)
