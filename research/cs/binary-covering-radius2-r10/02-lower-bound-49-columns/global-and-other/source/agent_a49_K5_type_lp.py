import numpy as np
from scipy.optimize import linprog
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
def run(tt,cap):
 t=sum(tt);s=44-2*t;L=158-sum(a*a for a in tt);V=[]
 for X in product(*(range(-a,a+1,2)for a in tt)):
  for W in range(-cap,cap+1,2):
   Y=W-5-2*sum(X)
   if abs(Y)>s or Y%2!=s%2:continue
   tmp=353-2*sum(a*a for a in tt)+2*sum(x*x for x in X)-W*W
   if tmp%4:continue
   j=tmp//4
   if not 0<=j<=L or j%2:continue
   V.append(tuple(X)+(Y,W,j))
 A=np.array(V,dtype=np.int64);M=[np.ones(len(V),int)];rhs=[63];N=list(tt)+[s]
 for i in range(6):
  M += [A[:,i],A[:,i]**2];rhs += [-N[i],64*N[i]-N[i]**2]
 for i,j in combinations(range(6),2):
  M.append(A[:,i]*A[:,j]);rhs.append(-N[i]*N[j])
 M.append(A[:,7]);rhs.append(32*L)
 F=np.array(M,float);f=np.array(rhs,float);fs=np.maximum(np.max(abs(F),axis=1),abs(f));fs[fs==0]=1
 r=linprog(np.zeros(len(V)),A_eq=F/fs[:,None],b_eq=f/fs,bounds=(0,None),method='highs')
 print(tt,len(V),r.success,flush=True)
for tt in combinations_with_replacement(range(1,5),5):run(tt,11)
