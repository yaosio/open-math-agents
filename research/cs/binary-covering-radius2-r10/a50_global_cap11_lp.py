from hyperplane_split_lp import K
from math import comb
import numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
for cap in [16,14,12,10,8]:
 for sig in [0,1]:
  v=[w for w in range(0,cap+1,2)if sig or w%4==2]
  eq=[[1]*len(v),[w*w for w in v]];rhs=[1023,1024*50-2500]
  if sig:eq.append([int(w%4==0)for w in v]);rhs.append(512)
  ub=[];ur=[]
  for k in range(2,51,2):
   r=[-K(50,k,(50-w)//2)for w in v];c=comb(50,k)
   if k==2:eq.append(r);rhs.append(c)
   else:ub.append(r);ur.append(c)
  ub.append([-w**4 for w in v]);ur.append(-(1024*(2500+4*(1023+3*202))-50**4))
  # max pair mult13: e=m-1, sum e=202, e<=12 -> sum m²<=1023+404+2424
  ub.append([w**4 for w in v]);ur.append(1024*(2500+4*(1023+404+10*202))-50**4)
  E=np.array(eq,float);B=np.array(rhs,float);G=np.array(ub,float);h=np.array(ur,float);es=np.maximum(abs(E).max(axis=1),abs(B));gs=np.maximum(abs(G).max(axis=1),abs(h));es[es==0]=1;gs[gs==0]=1
  lp=linprog(np.zeros(len(v)),A_eq=E/es[:,None],b_eq=B/es,A_ub=G/gs[:,None],b_ub=h/gs,bounds=(0,None),method='highs')
  if not lp.success:print(cap,sig,'LP infeasible',flush=True);continue
  r=milp(np.zeros(len(v)),integrality=np.ones(len(v)),bounds=Bounds(0,1023),constraints=[LinearConstraint(E/es[:,None],B/es,B/es),LinearConstraint(G/gs[:,None],-np.inf,h/gs)],options={'time_limit':2})
  if r.x is not None:
   z=[int(round(x))for x in r.x];ok=all(sum(x*y for x,y in zip(row,z))==b for row,b in zip(eq,rhs))and all(sum(x*y for x,y in zip(row,z))<=b for row,b in zip(ub,ur))
   print(cap,sig,'relaxation',ok,list(zip(v,z)),flush=True)
  else:print(cap,sig,'milp',r.status,flush=True)
