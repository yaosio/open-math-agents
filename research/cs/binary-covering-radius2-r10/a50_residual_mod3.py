from functools import lru_cache
# Optimize total squared excess, given mod3 support and residue counts.
# p=number residue1, n=number residue2; b>=50, b=2 mod3, p=0 mod3, n=2 mod3.
# Pair constraints 2S+X>=2z+p and S+2X>=z+2p.
from scipy.optimize import milp,Bounds,LinearConstraint
import numpy as np
from math import comb
for cap in range(2,12):
 vals=np.arange(1,cap,dtype=int);p=(vals%3==1).astype(int);n=(vals%3==2).astype(int)
 best=-1;witness=None;nf=0
 for P in range(0,203,3):
  for N in range(2,102,3):
   b=P+N
   if b<50 or P+2*N>202:continue
   z=1023-b;S=comb(P,2)+comb(N,2);X=P*N
   if 2*S+X<2*z+P or S+2*X<z+2*P or S+X<z+P:continue
   # total mass difference must be 0 mod3
   if (202-P-2*N)%3:continue
   eq=np.stack([vals,p,n])
   if cap==2:continue
   sol=milp(-vals**2,integrality=np.ones(len(vals)),bounds=Bounds(0,np.inf),constraints=[LinearConstraint(eq,[202,P,N],[202,P,N])],options={'time_limit':1})
   if sol.x is not None:
    x=np.rint(sol.x).astype(int)
    if np.all(eq@x==[202,P,N]):
     nf+=1;rr=int((vals**2)@x)
     if rr>best:best=rr;witness=(P,N,x.tolist())
 print(cap,'max square',best,'witness',witness,'feasible count patterns',nf,flush=True)
