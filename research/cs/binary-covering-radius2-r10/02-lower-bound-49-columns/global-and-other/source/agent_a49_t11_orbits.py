from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from itertools import product
def prob(n,a,c):
 return Fraction(sum(comb(c,k)*comb(n-c,a-k)for k in range(max(0,a-(n-c)),min(a,c)+1)if k%2),comb(n,a))
def run(l,U=13):
 n=11-l;dirs=[(a,b)for a in range(l//2+1)for b in range(n+1)if a+b>0 and (a+b)%2==0]
 chars=[(c,d)for c in range(0,l+1,2)for d in range(n+1)if 1<=c+d<=5]
 rows=[];bounds=[]
 for c,d in chars:
  x=11-2*(c+d)
  J=[j for j in range(34)if any(w*w-2*x*x==111-4*j for w in range(1,U+1,2))]
  if not J:print(l,'no allowed j',c,d);return
  p=[prob(l,a,c)+prob(n,b,d)-2*prob(l,a,c)*prob(n,b,d)for a,b in dirs]
  rows.append(p);bounds.append((min(J),max(J),c,d,J))
 A=[];b=[]
 for p,(lo,hi,*_) in zip(rows,bounds):
  A+=[list(map(float,p)),[-float(x)for x in p]];b+=[hi,-lo]
 r=linprog([0]*len(dirs),A_ub=A,b_ub=b,A_eq=[[1]*len(dirs)],b_eq=[33],bounds=(0,None),method='highs')
 print('rel',l,'chars',len(chars),'dirs',len(dirs),r.message)
 if r.success:print([(d,round(x,3))for d,x in zip(dirs,r.x)if x>1e-8])
 else:
  # Choose nonnegative weights for contradictions; Farkas LP.
  A=np.array(A);b=np.array(b);res=linprog(np.r_[b,33],A_ub=-np.vstack([A,np.ones(len(dirs))]).T,b_ub=[0]*len(dirs),bounds=[(0,1)]*len(b)+[(-1,1)],method='highs')
  w=[Fraction(float(x)).limit_denominator(10000)for x in res.x]
  coeff=[]
  for j in range(len(dirs)):
   coeff.append(w[-1]+sum((w[2*k]-w[2*k+1])*p[j]for k,p in enumerate(rows)))
  rhs=w[-1]*33+sum(w[2*k]*bb[1]-w[2*k+1]*bb[0]for k,bb in enumerate(bounds))
  print('cert',rhs,'mincoeff',min(coeff),'weights',[(ch,bb[4],w[2*k],w[2*k+1])for k,(ch,bb)in enumerate(zip(chars,bounds))if w[2*k]or w[2*k+1]],'total',w[-1])
  assert rhs<0 and min(coeff)>=0
for l in [4,6,8,10]:run(l)
