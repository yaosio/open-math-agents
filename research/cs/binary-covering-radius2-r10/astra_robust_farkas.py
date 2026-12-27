from scipy.optimize import linprog
import numpy as np
def cert_group(E,b,G):
 """Columns are grouped, each has exactly one 1 in first G rows. Rounding can be repaired exactly by raising group multipliers."""
 E=np.asarray(E,dtype=np.int64);b=np.asarray(b,dtype=np.int64)
 assert np.all(E[:G].sum(axis=0)==1)
 scale=np.maximum(1,np.max(abs(E),axis=1));L=E/scale[:,None];B=b/scale
 p=linprog(B,A_ub=-L.T,b_ub=np.zeros(E.shape[1]),bounds=[(-1,1)]*len(b),method='highs')
 if not p.success or p.fun>=-1e-8:return None
 y0=p.x/scale
 for scale2 in (10**6,10**9,10**12,10**15):
  y=[round(float(x)*scale2)for x in y0]
  # Python int arithmetic avoids overflow
  v=[sum(x*int(t)for x,t in zip(y,c))for c in E.T]
  shift=max(0,-min(v))
  for i in range(G):y[i]+=shift
  rhs=sum(x*int(t)for x,t in zip(y,b))
  if rhs<0 and all(x+shift>=0 for x in v):return y,rhs
 return None
