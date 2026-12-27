"""Exact rationalizable cutting-plane relaxation from fixed small sign singleton layer.
Floating optimization only proposes integer certificate; verification minimization is exact.
"""
import sys,json,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack
r,w,a,b,case=map(int,sys.argv[1:6])
it=iter(map(int,open('a50-t10-rank8-twosided-max-options.in').read().split()))
for R in range(next(it)):
 gh=next(it);M=[next(it)for _ in range(8)];O={}
 for k in range(11):
  for q in range(2):O[k,q]=[[next(it)for _ in range(8)]for j in range(next(it))]
 if R==r:break
z=10-w;rel=((1<<w)-1)<<z;g=((1<<a)-1)|(((1<<b)-1)<<z);X=[0];B=[]
for x in range(1,512):
 if not (x&rel).bit_count()%2 and x not in X:B.append(x);X += [y^x for y in X]
j=2 if M[2]<=M[3] else 3;K=M[j];P=list(map(int,open(f'a50-t10-rank8-W14-r{r}-w{w}-a{a}-b{b}.out').read().splitlines()[case].split()))[:K]
assert len(X)==256 and len(P)==K
O2=[np.array([v for v in O[x.bit_count(),(x&g).bit_count()%2] if v[j]==K-2*sum((p&i).bit_count()%2 for p in P)],dtype=np.int16) for i,x in enumerate(X)if i]
assert all(len(A)for A in O2)
sizes=np.array([len(A)for A in O2]); starts=np.r_[0,np.cumsum(sizes)[:-1]];D=np.concatenate(O2);chars=np.repeat(np.arange(1,256),sizes)
E=csr_matrix((np.ones(len(D)),(chars-1,np.arange(len(D)))),shape=(255,len(D)));E=hstack([E,csr_matrix((255,1))]).tocsr()
C=np.array([[1-2*((i&x).bit_count()%2)for i in range(1,256)]for x in range(256)],dtype=np.int16)
# row descriptor (point, component weights, upper bound), integer Fourier residual without principal.
Dpts=[sum(((x>>i)&1)<<k for k,x in enumerate(B))for i in range(10)]
from collections import Counter
DD=Counter(x^y for i,x in enumerate(Dpts)for y in Dpts[i+1:])
rows=[]
for p in range(256):
 for i in range(8):
  if i==j:continue
  a0=np.zeros(8,dtype=np.int16);a0[i]=-1;rows.append((p,a0,M[i]))
  a0=-a0
  if i in (0,1,4,5):upper=9-(DD[p] if i<4 else 0) if p or i>=4 else 0
  else:upper=0 if i<4 and p in Dpts else 1
  rows.append((p,a0,256*upper-M[i]))
 for i,k in [(2,3),(6,7)]:
  v=np.zeros(8,dtype=np.int16);v[i]=v[k]=1
  rows.append((p,v,256-M[i]-M[k]))
rowP=np.array([x[0]for x in rows]);rowV=np.array([x[1]for x in rows]);rhs=np.array([x[2]for x in rows],dtype=np.int64)
def getrows(ids):
 return np.array([(D@rowV[i])*C[rowP[i],chars-1]for i in ids],dtype=np.int16)
def violation(Y):
 # physical inverse weighted character coefficients (without principal)
 inv=C@Y
 return np.sum(inv[rowP]*rowV,axis=1)-rhs
selected=[];selectedset=set();Y=np.zeros((255,8))
for u,A in enumerate(O2):Y[u]=A[0]
c=np.r_[np.zeros(len(D)),1.]
for t in range(15):
 v=violation(Y);new=[int(i)for i in np.argsort(-v)[:256]if v[i]>1e-7 and i not in selectedset][:64]
 if not new:print('NO CUT',t,flush=True);break
 selected+=new;selectedset.update(new);mat=getrows(selected)
 A=hstack([csr_matrix(mat),csr_matrix(-np.ones((len(selected),1)))]).tocsr()
 l=linprog(c,A_ub=A,b_ub=rhs[selected],A_eq=E,b_eq=np.ones(255),bounds=(0,None),method='highs',options={'time_limit':8})
 print('iter',t,'rows',len(selected),'status',l.status,'obj',l.fun,flush=True)
 if not l.success:break
 if l.fun>1e-7:
  y=-l.ineqlin.marginals
  for scale in [1000000,100000000,10000000000]:
   weight=np.rint(np.maximum(0,y)*scale).astype(np.int64)
   V=weight@mat.astype(np.int64);lb=int(np.minimum.reduceat(V,starts).sum());ub=int(weight@rhs[selected])
   if lb>ub:
    cert={'root':r,'w':w,'a':a,'b':b,'case':case,'P':P,'rows':[[int(rowP[i]),rowV[i].tolist(),int(rhs[i]),int(q)]for i,q in zip(selected,weight)if q],'lb':lb,'ub':ub}
    json.dump(cert,open(f'a50-t10-rank8-fixedS-LP-r{r}-w{w}-a{a}-b{b}-i{case}.json','w'))
    print('EXACT CERT',lb-ub,flush=True);sys.exit(0)
  print('no rationalized cert',flush=True);break
 Y=np.add.reduceat(l.x[:-1,None]*D,starts,axis=0)
