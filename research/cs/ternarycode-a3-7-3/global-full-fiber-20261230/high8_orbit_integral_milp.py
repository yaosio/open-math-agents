"""Try integer orbit-population relaxation. No claim from solver numerics."""
import numpy as np,time,sys
from scipy.sparse import load_npz,vstack,diags
from scipy.optimize import milp,Bounds,LinearConstraint
base='/tmp/a373-high8-integral-'
D=np.load(base+'bounds.npz');w=D['wt'];nx=int(D['nx']);n=len(w)
A=load_npz(base+'ub.npz');E=load_npz(base+'eq.npz')
M=vstack([A,E]).tocsr()@diags(1/w)
lo=np.r_[np.full(A.shape[0],-np.inf),D['eq']]
hi=np.r_[D['ub'],D['eq']]
limits=np.minimum(w,4950);limits[:nx]=np.minimum(w[:nx],100)
for level in (nx,n):
 t=time.monotonic()
 I=np.arange(n)<level
 r=milp(np.zeros(n),integrality=I.astype(np.int8),bounds=Bounds(np.zeros(n),limits),constraints=LinearConstraint(M,lo,hi),options={'time_limit':120.0,'disp':True,'mip_rel_gap':0})
 print('integer variables',level,'status',r.status,r.message,'elapsed',time.monotonic()-t,flush=True)
 if r.x is not None:
  print('orbit populations',np.round(r.x[:nx],7),'fractional pair counts',sum(abs(r.x[nx:]-np.rint(r.x[nx:]))>1e-5),'max row violation',max(np.max(M@r.x-hi),np.max(lo-M@r.x)),flush=True)
  np.save('/tmp/a373-high8-orbit-integral-sol-'+str(level)+'.npy',r.x)
