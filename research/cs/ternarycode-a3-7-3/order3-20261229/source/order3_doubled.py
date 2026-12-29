"""Orbit packing for a code invariant under (012)(345). Exact graph construction; LP bounds only exploratory unless rationally certified."""
import numpy as np,itertools as it
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
from scipy.sparse import csr_matrix, vstack
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8)
P=np.array([3**i for i in reversed(range(7))]); N=len(W)
G=W[:,[1,2,0,4,5,3,6]]@P
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[]; idx=np.full(N,-1,dtype=int)
for a in range(N):
 if idx[a]!=-1:continue
 t=sorted({a,G[a],G[G[a]]}); idx[t]=-2
 if len(t)==1 or D[t[0],t[1]]>=3:
  idx[t]=len(O);O.append(t)
 # -2 marks ineligible
idx[idx==-2]=-1
# note: loop revisit ineligible orbits harmless, no eligible orbit missed
wt=np.array([len(o) for o in O]); nf=(wt==1).astype(int)
F=np.flatnonzero(nf);print('orbits',len(O),'fixed',len(F),flush=True)
# one row of ball packing per orbit of centers (all centers in same orbit give identical constraints)
A=np.column_stack([np.count_nonzero(D[:,o]<=1,axis=1) for o in O]);assert (A<=1).all()
A=np.unique(A,axis=0)
# Coordinate-symbol slices: prior board proved <=37 for any 100 code, 2-symbol sections <=70; coordinates repeated by invariance.
S=np.array([[np.sum(W[o,i]==v) for o in O] for i in (0,3,6) for v in range(3)])
T=np.array([[np.sum((W[o,i]==v)&(W[o,j]==u)) for o in O] for i in range(7) for j in range(i+1,7) for v in range(3) for u in range(3)])
# any 2-coordinate section is A3(5,3)=18
U=vstack([csr_matrix(A),csr_matrix(S),csr_matrix(T),csr_matrix(wt[None,:]),csr_matrix(nf[None,:])],format='csr')
lo=np.r_[np.full(len(A)+len(S)+len(T),-np.inf),100,0]; hi=np.r_[np.ones(len(A)),np.full(len(S),37),np.full(len(T),18),100,0]
for f in (7,4,1):
 lo[-1]=hi[-1]=f
 ub=np.ones(len(O)); lb=np.zeros(len(O))
 # fixed codeword present and map to zero via repeated-triple symbol permutations
 j=idx[0];assert j>=0 and wt[j]==1;lb[j]=1
 # enforce conflicts w zero
 for i,o in enumerate(O):
  if i!=j and np.any(D[0,o]<3):ub[i]=0
 res=milp(np.zeros(len(O)),integrality=np.ones(len(O)),bounds=Bounds(lb,ub),constraints=LinearConstraint(U,lo,hi),options={'time_limit':25,'disp':False});print('f',f,res.status,res.message,flush=True)
 if res.x is not None:
  X=[v for i,o in enumerate(O) if res.x[i]>.5 for v in o];print('size',len(X),'min d',min(D[a,b] for a,b in it.combinations(X,2)));np.savetxt('/tmp/order3-candidate.txt',W[X],fmt='%d',delimiter='')
