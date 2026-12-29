"""Exact integral upper bound from fractional clique packing dual.
All candidate constraints are subsets of radius-one balls or two-coordinate fibers.
No cap is an exclusion; LP is a necessary relaxation only."""
from itertools import product,combinations
import numpy as np,json,time
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
rows=[np.flatnonzero(D[i]<=1) for i in range(len(F))]
for K in combinations(range(7),5):
 z=F[:,K]@np.array([81,27,9,3,1])
 rows.extend(np.flatnonzero(z==i) for i in range(243))
r=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);c=np.concatenate(rows)
A=coo_matrix((np.ones(len(r)),(r,c)),shape=(len(rows),len(F))).tocsr()
R=[];t0=time.monotonic()
for d in (28,27):
 Q=json.load(open(f'/tmp/a373-steiner-shells-{d}.json'))
 # degree 28 first, then only 30 representative degree27 as pilot
 for k,shell in enumerate(Q if d==28 else Q[:30]):
  z=np.array([[0]*7]+shell,dtype=np.int8)@np.array([729,243,81,27,9,3,1])
  good=np.flatnonzero(np.all(D[:,z]>=3,axis=1));M=A[:,good]
  # Include only nonempty rows (including singleton).
  non=np.flatnonzero(np.asarray(M.getnnz(axis=1))>0);M=M[non,:]
  res=linprog(-np.ones(len(good)),A_ub=M,b_ub=np.ones(len(non)),bounds=(0,None),method='highs')
  assert res.success
  scale=1000000;v=np.maximum(0,np.ceil(-res.ineqlin.marginals*scale)).astype(np.int64)
  # exact dual check and repair if a rounding error exists
  coverage=M.T@v
  assert np.all(coverage>=scale)
  ub=int(sum(v));total=(d+1)+ub//scale
  r=dict(d=d,i=k,candidates=len(good),bound=total,dual_num=ub,scale=scale,dual=[(int(non[j]),int(x)) for j,x in enumerate(v) if x])
  R.append(r);print(d,k,len(good),total,'sec',round(time.monotonic()-t0,2),flush=True)
  with open('/tmp/a373-steiner-shell-extension-lp.json','w') as f:json.dump(R,f)
