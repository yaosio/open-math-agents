import numpy as np,itertools as it,sys
from scipy.optimize import milp, linprog, Bounds, LinearConstraint
from scipy.sparse import csr_matrix,vstack
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[tuple(sorted({i,g[i],g[g[i]]})) for i in range(N) if i==min(i,g[i],g[g[i]]) and (i==g[i] or D[i,g[i]]>=3)]
A=np.column_stack([np.count_nonzero(D[:,o]<=1,axis=1) for o in O]);assert (A<=1).all();A2=[]
wt=np.array([len(o) for o in O]);Fidx=np.flatnonzero(wt==1)
for I in it.combinations(range(7),5):
 a=W[:,I]@np.array([81,27,9,3,1]);u=np.zeros((243,len(O)),dtype=np.int8)
 for j,o in enumerate(O):u[a[list(o)],j]=1
 A2.append(u)
A=np.unique(np.vstack((A,*A2)),axis=0);A=A[np.sum(A,axis=1)>1]
for case,line in enumerate(open('/tmp/a373-largeM.txt'),1):
 T=[81+int(x) for x in line.split()] # 001 prefix has base3 value1
 forced=sorted({i for t in T for i in (t,g[t],g[g[t]])}); assert len(forced)==21 and min(D[a,b] for a,b in it.combinations(forced,2))>=3
 inds=np.array([i for i,o in enumerate(O) if min(D[o[0],forced])>=3]); n=len(inds); S=[O[i] for i in inds];w=wt[inds];print('case',case,'residual moving',sum(w==3),'fixed',sum(w==1),flush=True)
 # all radius1 + projection packing; fixed objects satisfy independence. Add capped 6 for D fibers in both blocks.
 U=csr_matrix(A[:,inds]);hi=np.ones(len(A));slices=[];limits=[]
 for sub in (slice(0,3),slice(3,6)):
  for pat in it.product(range(3),repeat=3):
   count=int(sum(np.all(W[forced,sub]==pat,axis=1))); cap=6 if len(set(pat))==3 else 9
   for b in it.product(range(3),repeat=3):
    if sum(x!=y for x,y in zip(pat,b))!=1:continue
    a=int(sum(np.all(W[forced,sub]==b,axis=1)))
    if a>=7:cap=min(cap,9-a)
    elif a>=3:cap=min(cap,6)
   slices.append([np.sum(np.all(W[list(o),sub]==pat,axis=1)) for o in S]);limits.append(cap-count)
 U=vstack([U,csr_matrix(np.array(slices))]);hi=np.r_[hi,limits];res=linprog(-w,A_ub=U,b_ub=hi,bounds=(0,1),method='highs');print('LP upper', None if not res.success else round(-res.fun+21,6),flush=True)
 if res.success and -res.fun<79-1e-6:continue
 for f in (7,4,1):
  if sum(w==1)<f:continue
  Q=vstack([U,csr_matrix(w[None,:]),csr_matrix((w==1)[None,:])]);lower=np.r_[np.full(len(hi),-np.inf),79,f];upper=np.r_[hi,79,f]
  res=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(0,1),constraints=LinearConstraint(Q,lower,upper),options={'time_limit':8});print(case,f,res.status,res.message,flush=True)
  if res.x is not None:
   C=forced+[x for i,o in enumerate(S) if res.x[i]>.5 for x in o];print('candidate',len(C),min(D[a,b] for a,b in it.combinations(C,2)),flush=True);np.savetxt('/tmp/a373-solution.txt',W[C],fmt='%d',delimiter='')
