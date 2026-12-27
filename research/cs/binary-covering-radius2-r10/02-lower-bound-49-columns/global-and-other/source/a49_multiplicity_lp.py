"""Conditional norm quotient multiplicity LP for full/near-full affine span of double fibres."""
import numpy as np
from scipy.optimize import linprog
import time
from math import comb
N=49
# all nonzero character q in F2^9, matrix of character evaluation over possible excess coordinates.
M=np.array([[(x*y)&0 for y in range(1,512)] for x in range(1,512)],dtype=np.int8)
for i in range(1,512):
 M[i-1]=[(i&j).bit_count()%2 for j in range(1,512)]
def candidates(t,rank):
 if t==rank+1:return [([0]+[1<<i for i in range(rank)],0)]
 if t==rank+2:return [([0]+[1<<i for i in range(rank)]+[(1<<k)-1],k) for k in range(2,rank+1)]
 raise ValueError
def test(t,rank,k,D,cap):
 L=154-t*t;s=N-2*t
 lb=[];ub=[]
 for i in range(1,512):
  X=sum(1-2*((i&d).bit_count()%2) for d in D)
  js=[]
  for W in range(-cap,cap+1,2):
   Y=W-2*X
   if abs(Y)>s:continue
   u=N-4+2*L+2*X*X-W*W
   if u%4==0 and 0<=u//4<=L:js.append(u//4)
  if not js:return 'empty'
  lb.append(min(js));ub.append(max(js))
 G=np.vstack((M,-M));h=np.r_[ub,-np.array(lb)]
 res=linprog(np.zeros(511),A_eq=np.ones((1,511)),b_eq=[L],A_ub=G,b_ub=h,bounds=(0,None),method='highs')
 return 'LP infeasible' if res.status==2 else 'LP feasible' if res.success else str(res.status)
if __name__=='__main__':
 t0=time.time()
 for cap in [15,13,11]:
  for t in [11,10,9]:
   for rank in [9,8,7]:
    if t-rank not in (1,2):continue
    for D,k in candidates(t,rank):
      print(cap,t,rank,k,test(t,rank,k,D,cap),round(time.time()-t0,2),flush=True)
