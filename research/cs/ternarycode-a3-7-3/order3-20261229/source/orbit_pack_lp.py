import numpy as np,itertools as it,sys
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W); P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[(i,g[i],g[g[i]]) for i in range(N) if i<g[i] and i<g[g[i]] and D[i,g[i]]>=3];R=np.array(O);print('moving orbits',len(O),flush=True)
A=np.column_stack([np.count_nonzero(D[:,o]<=1,axis=1) for o in O]);assert (A<=1).all(); A=np.unique(A,axis=0)
A2=[]
for I in it.combinations(range(7),5):
 a=(W[:,I]@np.array([81,27,9,3,1]))[R]; assert (np.sort(a,axis=1)[:,1:]!=np.sort(a,axis=1)[:,:-1]).all()
 u=np.zeros((243,len(O)),dtype=np.int8);u[a.ravel(),np.repeat(np.arange(len(O)),3)]=1;A2.append(u)
A2=np.unique(np.vstack(A2),axis=0);U=csr_matrix(np.unique(np.vstack((A,A2)),axis=0));print('constraints',U.shape,flush=True)
for f in (7,4,1):
 lns=open('/tmp/a373-fixed-%d.txt'%f).read().splitlines();
 for j,line in enumerate(lns[:int(sys.argv[1])]):
  F=[]
  for x in map(int,line.split()):
   a=x//9;b=x//3%3;c=x%3;F.append(int(np.array([a,a,a,b,b,b,c])@P))
  inds=np.flatnonzero(np.min(D[np.ix_(F,R[:,0])],axis=0)>=3)
  u=U[:,inds];keep=np.array(u.getnnz(axis=1)>1);u=u[keep];res=linprog(-np.ones(len(inds)),A_ub=u,b_ub=np.ones(u.shape[0]),bounds=(0,1),method='highs');print(f,j+1,len(inds),round(-res.fun,6) if res.success else res.message,flush=True)
