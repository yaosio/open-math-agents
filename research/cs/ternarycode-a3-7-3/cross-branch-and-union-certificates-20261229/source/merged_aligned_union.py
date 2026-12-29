"""Merge each of two most promising multi-parent unions with every
overlap>=100 neighbor, cap union size350. Exact LP integer bound and
scope-limited MIS decision. Selection rule explicitly finite."""
import json,subprocess,time
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
P=[list(map(int,l.split())) for l in open('/tmp/a373-alignment-batch-parents.txt').read().splitlines()[1:]]
R=json.load(open('/tmp/a373-aligned-multi-union.json'));U=[set().union(*(set(P[j]) for j in r['parents'])) for r in R]
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
rows=[np.flatnonzero(D[i]<=1) for i in range(len(F))]
for K in combinations(range(7),5):
 z=F[:,K]@np.array([81,27,9,3,1]);rows.extend(np.flatnonzero(z==i) for i in range(243))
r=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);c=np.concatenate(rows)
A=coo_matrix((np.ones(len(r)),(r,c)),shape=(len(rows),len(F))).tocsr()
Q={}
for i in (54,55):
 for j,s in enumerate(U):
  if i==j or len(U[i]&s)<100 or len(U[i]|s)>350:continue
  q=tuple(sorted(U[i]|s));Q[q]=(i,j)
Z=[];t=time.monotonic()
for k,(q,ij) in enumerate(sorted(Q.items(),key=lambda x:len(x[0]))):
 n=len(q);M=A[:,q];non=np.flatnonzero(np.asarray(M.getnnz(axis=1))>0);M=M[non,:]
 r=linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(non)),bounds=(0,None),method='highs');assert r.success
 scale=1000000;v=np.maximum(0,np.ceil(-r.ineqlin.marginals*scale)).astype(np.int64);assert np.all(M.T@v>=scale);ub=int(sum(v))
 status='LP excluded' if ub<100*scale else 'pending MIS'
 rec=dict(i=k,parents=ij,n=n,words=q,dual=[(int(non[j]),int(x)) for j,x in enumerate(v) if x],scale=scale,lp=ub/scale,status=status)
 Z.append(rec);print(k,ij,'union',n,'LP',ub/scale,status,'sec',round(time.monotonic()-t,3),flush=True)
Path('/tmp/a373-merged-aligned-union.json').write_text(json.dumps(Z))
print('total',len(Z),flush=True)
