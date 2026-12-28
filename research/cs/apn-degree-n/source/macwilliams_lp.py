"""Moment relaxation for a putative odd-sum APN graph code. Numerical LP diagnostic only."""
import numpy as np
from scipy.optimize import linprog
import math,sys
for n in map(int,sys.argv[1:] or range(3,13)):
 q=2**n
 w=np.arange(3,q//2+1)
 w=np.r_[0,w]  # 1,2 excluded by linear structure / weight-one obstruction
 # folded counts normalized by 2q^2; weight0 folded mass 1/q^2, central >= (q-1)/q^2
 # A_i together with A_(q-i)
 sign=(-1.)**w
 p0=np.ones(len(w));p1=(q-2*w)/q
 rows={0:p0,1:p1}
 for j in range(1,min(60,q-1)):
  rows[j+1]=((q-2*w)*rows[j]-j*rows[j-1])/(q-j)
 eq=[p0,sign,rows[2],rows[4],sign*rows[2]]
 rhs=[1.,0.,0.,0.,0.]
 # constant weights bounds: B4 at high is T. From every direction at least4 uncovered
 # q(q-1)/2 pairs; covered by t-planes 6 each, at least 4(q-1) uncovered.
 bub=[]; aub=[]
 for j in range(6,min(60,q),2):
  aub.append(-rows[j]);bub.append(0.)
 for j in range(4,min(60,q),2):
  aub.append(-sign*rows[j]);bub.append(0.)
 # rescale small values, solver numerical limitations
 aub.append(sign*rows[4]);bub.append((q*(q-1)/2-4*(q-1))/6/math.comb(q,4))
 # positivity/count lower bounds
 bounds=[(1/q**2,1/q**2)]+[(0,None)]*(len(w)-2)+[((q-1)/q**2,None)]
 def scale(A,b):
  r=np.maximum(np.max(np.abs(A),axis=1),1e-14)
  return np.array(A)/r[:,None],np.array(b)/r
 A,b=scale(eq,rhs);C,d=scale(aub,bub)
 res=linprog(np.zeros(len(w)),A_ub=C,b_ub=d,A_eq=A,b_eq=b,bounds=bounds,method='highs')
 print(n,q,res.status,res.message,flush=True)
 if res.success:
  print([(int(i),round(float(x)*2*q*q,4)) for i,x in zip(w,res.x) if x>1e-9][:28],flush=True)
