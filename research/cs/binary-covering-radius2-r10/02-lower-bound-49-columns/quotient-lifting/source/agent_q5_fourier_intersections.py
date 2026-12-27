import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
from itertools import combinations
import sys,json
R=int(sys.argv[1]);K=3*R-50
Reps=[list(map(int,l.split()))for l in open(f'q5-{R}profile-reps.txt')]
out={}
for i in map(int,sys.argv[2:]):
 p=Reps[i];S=p[1:R+1];L=set(p[R+1:]);codim=[1 if x in L else 2 for x in S]
 M=np.array(list(map(int,open(f'agent-q5-fourier{R}-all-{i}.out').read().split())),dtype=np.int64)
 if not len(M):print(i,'no patterns');continue
 masks=[1<<j for j in range(R)];target=[2**(5-c)-1 for c in codim]
 for k in range(2,5):
  for J in combinations(range(R),k):
   s=sum(codim[j]for j in J)
   if s<=4:masks.append(sum(1<<j for j in J));target.append(2**(5-s)-1)
 masks=np.array(masks,dtype=np.int64);target=np.array(target,dtype=np.int64);P=((M[:,None]&masks[None,:])==masks[None,:]).astype(np.int64)
 A=np.column_stack((P,-np.ones(len(P))));bounds=[(-1,1)]*R+[(0,1)]*(len(masks)-R)+[(None,None)]
 res=linprog(np.r_[-target,31],A_ub=A,b_ub=np.zeros(len(P)),bounds=bounds,method='highs')
 if not res.success:print(i,'solver failed',res.message);continue
 if res.fun< -1e-5:
  F=[Fraction(float(a)).limit_denominator(1000)for a in res.x[:-1]];k=lcm(*(f.denominator for f in F))
  if k>2**48:print(i,'denominator too big',k);continue
  w=np.array([int(f*k)for f in F],dtype=np.int64);mx=int((P@w).max());lhs=int(target@w)
  if lhs>31*mx and all(w[R:]>=0): print(i,'EXCLUDED',lhs,'>',31*mx,'features',sum(w!=0),'patterns',len(M));out[i]={'weights':[[int(m),int(a),int(t)]for m,a,t in zip(masks,w,target)if a],'lhs':lhs,'max':mx,'patterns':len(M)};continue
 print(i,'relaxation feasible',len(M),'margin',res.fun)
json.dump(out,open(f'q5-{R}fourier-intersection-certificates.json','w'),indent=2)
