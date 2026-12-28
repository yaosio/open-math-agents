# Fractional majority portfolio of triangulation types.
# A single nonnegative weight vector, with every realization S having
# strictly more than half of total weight, certifies pairwise intersection.
import numpy as np,time,json
from scipy.optimize import linprog
from pathlib import Path
p=Path(__file__).resolve().parent.parent
types=[int(x) for x in (p/'tri_type_dictionary.txt').read_text().split()]
raw=np.memmap(p/'tri_type_matrix.bin',mode='r',dtype=np.uint8).reshape(-1,512)
A=np.unpackbits(raw,axis=1,bitorder='little')[:,:len(types)].astype(np.float64)
n,m=A.shape
print('matrix',n,m,'cardinality min/mean/max',A.sum(1).min(),A.sum(1).mean(),A.sum(1).max(),flush=True)
t=time.perf_counter();active=set(np.argsort(A.sum(1))[:30].tolist())
c=np.zeros(m+1);c[-1]=-1;eq=np.ones((1,m+1));eq[0,-1]=0
for k in range(100):
 ids=list(active);C=np.c_[-A[ids],np.ones(len(ids))]
 z=linprog(c,A_ub=C,b_ub=np.zeros(len(ids)),A_eq=eq,b_eq=[1],bounds=[(0,None)]*m+[(0,1)],method='highs')
 assert z.success,z.message
 w,d=z.x[:-1],z.x[-1]
 scores=A@w;mn=scores.min()
 print(k,len(active),'LP upper',d,'global lower',mn,'support',sum(w>1e-10),'time',time.perf_counter()-t,flush=True)
 if mn>0.5+1e-6:
  for scale in [100,1000,10000,1000000]:
   W=np.round(w*scale).astype(np.int64)
   v=A.astype(np.int8)@W
   if 2*min(v)>sum(W):
    result={'weights':[(types[i],int(a)) for i,a in enumerate(W) if a>0],'total':int(sum(W)),'min':int(min(v)),'rows':n}
    print('EXACT PORTFOLIO',result,flush=True);(p/'portfolio.json').write_text(json.dumps(result));quit()
  raise RuntimeError('rounding')
 if d<=0.5+1e-10:
  y=-z.ineqlin.marginals
  for scale in [100,1000,10000]:
   Y=np.round(y*scale).astype(np.int64)
   cov=A[ids].astype(np.int8).T@Y
   if 2*max(cov)<sum(Y):
    cert={'weights':[(int(i),int(w)) for i,w in zip(ids,Y) if w>0],'total':int(sum(Y)),'max':int(max(cov))}
    print('EXACT DUAL OBSTRUCTION',cert,flush=True)
    (p/'portfolio_dual.json').write_text(json.dumps(cert))
    break
  else: print('Floating upper bound only')
  break
 if d-mn<=1e-9:break
 add=[i for i in np.argsort(scores)[:100] if i not in active]
 if not add:raise RuntimeError('stuck')
 active.update(add)
