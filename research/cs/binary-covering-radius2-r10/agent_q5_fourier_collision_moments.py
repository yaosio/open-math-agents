import numpy as np
from scipy.optimize import linprog
from itertools import combinations
import sys,json
R=int(sys.argv[1]);K=3*R-50
Reps=[list(map(int,l.split()))for l in open(f'q5-{R}profile-reps.txt')]
out={}
for i in map(int,sys.argv[2:]):
 p=Reps[i];S=p[1:R+1];L=set(p[R+1:]);codim=[1 if x in L else 2 for x in S];n=[2 if x in L else 3 for x in S]
 M=np.array(list(map(int,open(f'agent-q5-fourier{R}-all-{i}.out').read().split())),dtype=np.int64)
 masks=[1<<j for j in range(R)];target=[2**(5-c)-1 for c in codim];features=[[[m,1]]for m in masks]
 upperidx=[]
 for k in range(2,5):
  for J in combinations(range(R),k):
   s=sum(codim[j]for j in J)
   if s<=4:mask=sum(1<<j for j in J);features.append([[mask,1]]);target.append(2**(5-s)-1)
 for g in range(1,32):
  P=[(i,j)for i,j in combinations(range(R),2)if S[i]^S[j]==g];slack=sum(n[i]*n[j]for i,j in P)-32
  coef=[10 if n[i]==n[j]==3 else 3 if n[i]==n[j]==2 else 6 for i,j in P]
  need=12*slack+sum(w*(2**(5-codim[i]-codim[j])-1)for (i,j),w in zip(P,coef))
  upperidx.append(len(features));features.append([[(1<<i)|(1<<j),w]for(i,j),w in zip(P,coef)]);target.append(need)
  # Pair direction intersection maximum determined by individual slack.
  for (i,j),w in zip(P,coef):
   if n[i]==n[j]==3 and slack<5:ub=1 if slack<2 else 3
   elif slack<2:ub=2**(5-codim[i]-codim[j])-1
   else:continue
   upperidx.append(len(features));features.append([[(1<<i)|(1<<j),1]]);target.append(ub)
 target=np.array(target,dtype=np.int64);columns=[]
 for F in features:columns.append(sum(w*((M&m)==m).astype(np.int64)for m,w in F))
 P=np.column_stack(columns);A=np.column_stack((P,-np.ones(len(P))));U=set(upperidx);bounds=[(-1,1)if j<R else(-1,0)if j in U else(0,1)for j in range(len(features))]+[(None,None)]
 res=linprog(np.r_[-target,31],A_ub=A,b_ub=np.zeros(len(P)),bounds=bounds,method='highs')
 if not res.success:print(i,'solver failed',res.message);continue
 if res.fun< -1e-5:
  w=np.rint(res.x[:-1]*10000).astype(np.int64)
  for j in range(R,len(w)):w[j]=min(w[j],0)if j in U else max(w[j],0)
  mx=int((P@w).max());lhs=int(target@w)
  if lhs>31*mx: print(i,'EXCLUDED',lhs,'>',31*mx,'features',sum(w!=0),'patterns',len(M));out[i]={'weights':[[F,int(a),int(t),'upper'if j in U else 'exact' if j<R else 'lower']for j,(F,a,t)in enumerate(zip(features,w,target))if a],'lhs':lhs,'max':mx,'patterns':len(M)};continue
 print(i,'relaxation feasible',len(M),'margin',res.fun)
json.dump(out,open(f'q5-{R}fourier-collision-certificates.json','w'),indent=2)
