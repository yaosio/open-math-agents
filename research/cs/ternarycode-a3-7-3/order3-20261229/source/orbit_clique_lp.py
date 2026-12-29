# LP cutting planes: every conflict clique is a valid at-most-one constraint.
import numpy as np,itertools as it,sys
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W); P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[(i,g[i],g[g[i]]) for i in range(N) if i<g[i] and i<g[g[i]] and D[i,g[i]]>=3];R=np.array(O)
f=int(sys.argv[1]);case=int(sys.argv[2]);line=open('/tmp/a373-fixed-%d.txt'%f).read().splitlines()[case-1];F=[]
for x in map(int,line.split()):
 a=x//9;b=x//3%3;c=x%3;F.append(int(np.array([a,a,a,b,b,b,c])@P))
R=R[np.min(D[np.ix_(F,R[:,0])],axis=0)>=3]; n=len(R);conf=np.min(D[R[:,0,None,None],R[None,:,:]],axis=2)<3; np.fill_diagonal(conf,False); assert (conf==conf.T).all()
A=np.column_stack([np.count_nonzero(D[:,o]<=1,axis=1) for o in R]);assert (A<=1).all();A2=[]
for I in it.combinations(range(7),5):
 a=(W[:,I]@np.array([81,27,9,3,1]))[R];u=np.zeros((243,n),dtype=np.int8);u[a.ravel(),np.repeat(np.arange(n),3)]=1;A2.append(u)
A=np.unique(np.vstack((A,*A2)),axis=0);A=A[np.sum(A,axis=1)>1];U=csr_matrix(A);rng=np.random.default_rng(123)
for t in range(20):
 res=linprog(-np.ones(n),A_ub=U,b_ub=np.ones(U.shape[0]),bounds=(0,1),method='highs');assert res.success;x=res.x
 print(t,'constraints',U.shape[0],'upper',round(-res.fun,5),flush=True);cuts=set();
 # separate greedily from each positive start, repeated perturbed weights
 for k in range(4):
  order=np.argsort(-(x*(1+(k>0)*rng.random(n)*.8)))
  for v in np.flatnonzero(x>1e-7):
   cand=conf[v].copy();Q=[v]
   for j in order:
    if x[j]>1e-7 and cand[j]:Q.append(j);cand &=conf[j]
   if sum(x[Q])>1.00001:cuts.add(tuple(sorted(Q)))
 if not cuts:break
 rows=[]
 for c in cuts:
  assert conf[np.ix_(c,c)].sum()==len(c)*(len(c)-1);q=np.zeros(n,dtype=np.int8);q[list(c)]=1;rows.append(q)
 U=vstack([U,csr_matrix(np.array(rows))],format='csr')
