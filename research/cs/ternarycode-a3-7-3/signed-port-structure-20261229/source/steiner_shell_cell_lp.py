"""Augment ordinary clique packing LP using exact five-cell extension caps."""
from itertools import product,combinations
import numpy as np,json,time
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
rows=[np.flatnonzero(D[i]<=1) for i in range(len(F))]
for K in combinations(range(7),5):
 z=F[:,K]@np.array([81,27,9,3,1]);rows.extend(np.flatnonzero(z==i) for i in range(243))
start=len(rows)
for K in combinations(range(7),2):
 z=F[:,K]@np.array([3,1]);rows.extend(np.flatnonzero(z==i) for i in range(9))
r=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);c=np.concatenate(rows)
A=coo_matrix((np.ones(len(r)),(r,c)),shape=(len(rows),len(F))).tocsr()
R=[];t0=time.monotonic();d=28;Q=json.load(open(f'/tmp/a373-steiner-shells-{d}.json'))
for l in open('/tmp/a373-steiner-cell-caps28.txt'):
 z=list(map(int,l.split()));k=z[0];caps=z[1:190];assert len(caps)==189
 shell=Q[k];s=np.array([[0]*7]+shell,dtype=np.int8)@np.array([729,243,81,27,9,3,1])
 good=np.flatnonzero(np.all(D[:,s]>=3,axis=1));M=A[:,good]
 b=np.array([1]*start+caps,dtype=np.int64)
 non=np.flatnonzero(np.asarray(M.getnnz(axis=1))>0);M=M[non,:]
 res=linprog(-np.ones(len(good)),A_ub=M,b_ub=b[non],bounds=(0,None),method='highs')
 assert res.success
 scale=1000000;v=np.maximum(0,np.ceil(-res.ineqlin.marginals*scale)).astype(np.int64)
 assert np.all(M.T@v>=scale)
 ub=int(v@b[non]);total=d+1+ub//scale
 r=dict(d=d,i=k,candidates=len(good),bound=total,dual_num=ub,scale=scale,dual=[(int(non[j]),int(x)) for j,x in enumerate(v) if x])
 R.append(r);print(d,k,len(good),total,'maxcell',max(caps),'sec',round(time.monotonic()-t0,2),flush=True)
 with open('/tmp/a373-steiner-shell-cell-lp.json','w') as f:json.dump(R,f)
