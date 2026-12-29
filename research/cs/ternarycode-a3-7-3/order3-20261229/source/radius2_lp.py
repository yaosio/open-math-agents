import numpy as np,itertools as it,sys
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[(i,g[i],g[g[i]]) for i in range(N) if i<g[i] and i<g[g[i]] and D[i,g[i]]>=3];R=np.array(O)
f=int(sys.argv[1]);case=int(sys.argv[2]);line=open('/tmp/a373-fixed-%d.txt'%f).read().splitlines()[case-1];F=[]
for x in map(int,line.split()):
 a=x//9;b=x//3%3;c=x%3;F.append(int(np.array([a,a,a,b,b,b,c])@P))
R=R[np.min(D[np.ix_(F,R[:,0])],axis=0)>=3];n=len(R)
A=np.column_stack([np.count_nonzero(D[:,o]<=1,axis=1) for o in R]);assert (A<=1).all();A2=[]
for I in it.combinations(range(7),5):
 a=(W[:,I]@np.array([81,27,9,3,1]))[R];u=np.zeros((243,n),dtype=np.int8);u[a.ravel(),np.repeat(np.arange(n),3)]=1;A2.append(u)
A=np.unique(np.vstack((A,*A2)),axis=0);A=A[np.sum(A,axis=1)>1];U=csr_matrix(A);hi=np.ones(U.shape[0]);
for stage in ('baseline','fixed-radius2','all-radius2'):
 if stage=='fixed-radius2':
  Y=np.flatnonzero((g==np.arange(N))&(~np.isin(np.arange(N),F)));M=np.count_nonzero(D[Y[:,None,None],R[None,:,:]]<=2,axis=2);assert (M%3==0).all();U=vstack([U,csr_matrix(M//3)]);hi=np.r_[hi,np.full(len(Y),2)]
 if stage=='all-radius2':
  Y=np.flatnonzero(np.arange(N)<=np.minimum(g,g[g]));M=np.count_nonzero(D[Y[:,None,None],R[None,:,:]]<=2,axis=2);M+=6*np.any(Y[:,None,None]==R[None,:,:],axis=2);h=7-np.count_nonzero(D[np.ix_(Y,F)]<=2,axis=1)-6*np.isin(Y,F);U=vstack([U,csr_matrix(M)]);hi=np.r_[hi,h]
 res=linprog(-np.ones(n),A_ub=U,b_ub=hi,bounds=(0,1),method='highs');print(f,case,stage,'upper',round(-res.fun,5),flush=True)
