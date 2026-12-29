import numpy as np,itertools as it,sys
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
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
# Each 6-trit orbit has at most one chosen tail, with explicit allowed colors.
d={}
for i,o in enumerate(R):d.setdefault(tuple(o//3),[]).append(i)
Q=list(d); p=np.array(Q); colors=[set(R[i,0]%3 for i in d[o]) for o in Q]; L=len(Q); dd=np.min(np.count_nonzero(W[3*p[:,0,None,None],:6]!=W[3*p[None,:,:],:6],axis=-1),axis=2)
assert (dd==dd.T).all();print('projected',L,'colored',n,flush=True)
G=[sum(1<<j for j in range(L) if i!=j and dd[i,j]<=2) for i in range(L)]
cliques=[]
def bk(R,P,X):
 if not P and not X:cliques.append(R);return
 t=P|X;vs=[]
 while t:
  w=t&-t;t-=w;vs.append(w.bit_length()-1)
 u=max(vs,key=lambda k:(P&G[k]).bit_count()); q=P&~G[u]
 while q:
  w=q&-q;q-=w;j=w.bit_length()-1;bk(R+[j],P&G[j],X&G[j]);P-=w;X|=w
bk([], (1<<L)-1, 0);print('maximal cliques',len(cliques),'size',max(map(len,cliques)),flush=True)
rows=[];limits=[]
# exact max selection in each projection clique (at most 3 colors)
for c in cliques:
 best=1
 for i,j in it.combinations(c,2):
  if dd[i,j]>=2 and len(colors[i]|colors[j])>=2:
   best=2;break
 if best==2:
  for t in it.combinations(c,3):
   i,j,k=t
   if min(dd[i,j],dd[i,k],dd[j,k])<2:continue
   if any(len(set(v))==3 for v in it.product(*(colors[z] for z in t))):best=3;break
 r=np.zeros(n,dtype=np.int8)
 for j in c:r[d[Q[j]]]=1
 if np.sum(r)>best:rows.append(r);limits.append(best)
for j,o in enumerate(Q):
 if len(d[o])>1:
  r=np.zeros(n,dtype=np.int8);r[d[o]]=1;rows.append(r);limits.append(1)
for stage in ('baseline','projected clique capacities'):
 if stage!='baseline':U=vstack([U,csr_matrix(np.array(rows))]);hi=np.r_[hi,limits]
 res=linprog(-np.ones(n),A_ub=U,b_ub=hi,bounds=(0,1),method='highs');print(f,case,stage,'upper',round(-res.fun,5),flush=True)
