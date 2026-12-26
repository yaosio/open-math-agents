import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
import sys,json
R=int(sys.argv[1]);K=3*R-50
Reps=[list(map(int,l.split()))for l in open(f'q5-{R}profile-reps.txt')]
out={}
for i in map(int,sys.argv[2:]):
 p=Reps[i]; S=p[1:R+1];L=set(p[R+1:]);target=np.array([15 if x in L else 7 for x in S])
 M=list(map(int,open(f'agent-q5-fourier{R}-all-{i}.out').read().split()))
 if not M:print(i,'no patterns');continue
 P=np.array([[(m>>j)&1 for j in range(R)]for m in M])
 # Exact separation afterwards: LP only proposes a vector.
 A=np.column_stack((P,-np.ones(len(P))))
 res=linprog(np.r_[-target,31],A_ub=A,b_ub=np.zeros(len(P)),bounds=[(-1,1)]*R+[(None,None)],method='highs')
 if not res.success:print(i,'solver failed',res.message);continue
 if res.fun< -1e-5:
  F=[Fraction(float(a)).limit_denominator(1000)for a in res.x[:R]]
  k=lcm(*(f.denominator for f in F));w=np.array([int(f*k)for f in F],dtype=np.int64);mx=int((P@w).max());lhs=int(target@w)
  if lhs>31*mx:
   print(i,'EXCLUDED',lhs,'>',31*mx,'w',list(w),'patterns',len(M))
   out[i]={'w':list(map(int,w)),'lhs':lhs,'max':mx,'patterns':len(M)}
   continue
 print(i,'relaxation feasible',len(M),'margin',res.fun)
json.dump(out,open(f'q5-{R}fourier-avg-certificates.json','w'),indent=2)
