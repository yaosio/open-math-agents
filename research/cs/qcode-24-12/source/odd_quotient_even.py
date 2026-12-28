#!/usr/bin/env python3
"""Exploratory full low-order coset enumerator ILP. No floating infeasibility proof."""
import numpy as np
from math import comb
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix,csr_matrix
def dot(a,b):return (a&b).bit_count()%2
def K(j,w,n=24):return sum((-1)**h*3**(j-h)*comb(w,h)*comb(n-w,j-h) for h in range(max(0,j-(n-w)),min(j,w)+1))
def build(m,q,tag):
 N=1<<m;M=2048//N;D=N
 # high bit identifies parity p=1.
 types=[(x,w) for x in range(D) for w in range(9,25) if (w%2==int(x>=N)) and (w%4==2*q[x])]
 i={(x,w):j for j,(x,w) in enumerate(types)}
 off=len(types);d=off+4*D
 ix=lambda y,j:off+4*y+j-1
 low=np.zeros(d);high=np.full(d,np.inf)
 for y in range(D):
  for j,u in enumerate((2,2,48,828),1):high[ix(y,j)]=u if y else u//2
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
 for y in range(D):
  add([(ix(y,1),1),(ix(y,2),1)],0,2 if y else 1)
  add([(ix(y,1),24),(ix(y,3),1)],0,48 if y else 24)
  add([(ix(y,1),140),(ix(y,2),74),(ix(y,3),9),(ix(y,4),3)],1018 if y else 509,2556 if y else 1278)
 # count total slack exactly from QO polynomial
 Q=sum(q)*M
 add([(i[x,w],(386+41*K(1,w)+19*K(2,w)+3*K(3,w)+K(4,w)-128*(w%2)-4*(-1)**w*(K(1,w)+K(2,w))-512*(w%4==2))//512) for x,w in types]+[(ix(0,1),32),(ix(0,2),32)],0,496-Q)
 A=lil_matrix((len(rows),d))
 for r,row in enumerate(rows):
  for j,v in row.items():A[r,j]=v
 print(tag,'m',m,'Q',Q,'vars',d,'rows',len(rows),flush=True)
 r=milp(np.zeros(d),integrality=np.ones(d),bounds=Bounds(low,high),constraints=LinearConstraint(csr_matrix(A),lo,hi),options={'time_limit':30})
 print(tag,'status',r.status,r.message,flush=True)
 if r.x is not None:
  y=np.rint(r.x).astype(int);print('replay',all(l-1e-8<=sum(y[j]*v for j,v in row.items())<=h+1e-8 for row,l,h in zip(rows,lo,hi)),'T',sum(y[i[x,w]] for x,w in types if w in (12,24)),'shadow1/2',y[ix(0,1)]+y[ix(0,2)],'global',[(w,sum(y[i[x,ww]] for x,ww in types if ww==w)) for w in range(9,25)],flush=True)
if __name__=='__main__':
 import sys
 case=sys.argv[1]
 if case=='0':build(0,[0],'q0')
 if case=='256':build(3,[int(x==1) for x in range(8)],'q256')
 if case=='384':build(5,[int(bool(x&16) and (((x&1)!=0 and (x&2)!=0)^((x&4)!=0 and (x&8)!=0))) for x in range(32)],'q384')
 if case=='448':build(6,[int((x&7==1)^(x>>3==1)) for x in range(64)],'q448 origin both0')
