import numpy as np
from scipy.optimize import linprog
from math import comb
from pathlib import Path
W=[1,-3,5,-7,9,-11,13]
C0=43435;C1=255;Q=1024*49-49**2;E=153
types=np.loadtxt('a49-3quotient-types.txt',dtype=int)
qd=np.loadtxt('quadratic-3subspaces.txt',dtype=int)
Qv=np.array([((w-1)//4)%2 for w in W])
for cap in [13,11]:
 H=types[:,0:7];T=types
 if cap==11:
  T=types[types[:,6]==0];H=T[:,:7]
 w=np.array(W);S1=H@w;S2=H@(w*w);S3=H@(w**3);S4=H@(w**4)
 J=H@Qv;J1=H@(w*Qv);J2=H@(w*w*Qv)
 for r,f,q,*cts in qd.tolist():
  ct=cts[:5]
  for zero in [0,1]:
   S=1024*zero-49
   rows=[];rhs=[]
   for (ra,wt),n in zip([(0,0),(0,4),(2,2),(2,4),(2,6)],ct):
    rows.append(((T[:,7]==ra)&(T[:,8]==wt)).astype(int));rhs.append(n)
   rows.extend([S1,S2,S1*S1-S2,C0*(S1*S2-S3)+C1*S3,C0*(S2*S2-S4)+C1*S4,
               C0*(J*S1-J1)+C1*J1,C0*(J*S2-J2)+C1*J2])
   rhs.extend([C0*S,C0*Q,C1*(S*S-Q),C0*C1*S*Q,C0*C1*Q*Q,C0*C1*q*S,C0*C1*q*Q])
   # Fourth moment from excess upper/lower; Ehat=(W²−47)/2 for nontriv.
   p4=4*(1024*(9 if cap==13 else 3)*E-E*E)+94*Q-47*47*1023
   p4lo=4*(1024*E-E*E)+94*Q-47*47*1023
   A=np.array(rows,dtype=float);b=np.array(rhs,dtype=float);sc=np.maximum(np.max(abs(A),axis=1),abs(b));sc[sc==0]=1
   G=np.array([S4,-S4],dtype=float);g=np.array([C0*p4,-C0*p4lo],float);gs=np.maximum(np.max(abs(G),axis=1),abs(g))
   res=linprog(np.zeros(len(T)),A_eq=A/sc[:,None],b_eq=b/sc,A_ub=G/gs[:,None],b_ub=g/gs,bounds=(0,None),method='highs')
   print(cap,r,f,q,zero,res.status,flush=True)
