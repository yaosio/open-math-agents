import numpy as np
from scipy.optimize import linprog
from additive_rank import back,ds
G=[[set(),set(),{0}]];E=[]
for k in range(1,11):
 G=back(G);E.extend((ds(u,k),ds(v,k)) for u,e in enumerate(G) for v in e[0])
E.extend((list(map(int,a)),list(map(int,b))) for a,b in [('0010101211111112','0010110110110110'),('0010110100000000','0010101101000000')])
for init in range(0,7):
 for period in range(1,7):
  A=np.zeros((len(E),2*(init+period)),np.int16)
  for row,(a,b) in enumerate(E):
   for i,(x,y) in enumerate(zip(a,b)):
    t=i if i<init else init+(i-init)%period
    if x:A[row,2*t+x-1]+=1
    if y:A[row,2*t+y-1]-=1
  # same deltas deduplicate
  A=np.unique(A,axis=0)
  r=linprog(np.zeros(A.shape[1]),A_ub=A,b_ub=-np.ones(len(A)),bounds=[(None,None)]*A.shape[1],method='highs')
  if r.success:print('initial',init,'period',period,'weights',r.x.reshape(-1,2).tolist(),'unique',len(A),flush=True)
