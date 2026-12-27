from pathlib import Path
import numpy as np,sys,time,json
from scipy.optimize import linprog
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]).read_text().splitlines();mode=sys.argv[3];method=sys.argv[4]if len(sys.argv)>4 else 'highs-ds';lim=int(sys.argv[5])if len(sys.argv)>5 else 100
start=time.time();closed=0;out=[]
for raw in P[:lim]:
 idx,nn,*W=map(int,raw.split());g=G[idx];n=g[0]-63;A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=int((g[1+k//6]-63)>>(5-k%6)&1);k+=1
 ii,jj=np.triu_indices(n,1);W=np.array(W,dtype=np.int64);V=((W[None,:]>>ii[:,None])^(W[None,:]>>jj[:,None]))&1
 lo=np.where(A[ii,jj],16,10);hi=np.where((A[ii,jj]>0)|((A@A)[ii,jj]>0),lo,14)
 if mode=='full':ids=np.arange(2*len(ii));AA=np.empty((len(ids),nn),dtype=np.int64);AA[::2]=V;AA[1::2]=-V;b=np.empty(len(ids),dtype=np.int64);b[::2]=hi;b[1::2]=-lo
 else:
  ix=(A[ii,jj]>0);fixed=(A@A)[ii,jj]>0
  if mode in ('edges','row','dist3','dist4'):up=ix;down=ix if mode in ('edges','row') else ((np.linalg.matrix_power(A+np.eye(n,dtype=np.int64),3 if mode=='dist3'else 4)[ii,jj]>0)&~fixed)|ix
  elif mode=='lower':up=ix;down=~fixed|ix
  elif mode=='no-neighbor':up=~fixed|ix;down=~fixed|ix
  else:raise ValueError(mode)
  ids=np.r_[2*np.flatnonzero(up),2*np.flatnonzero(down)+1];AA=np.vstack((V[up],-V[down]));b=np.r_[hi[up],-lo[down]]
 if mode=='row':
  RR=[]
  for v in range(n):
   sub=((ii==v)|(jj==v))&~ix&~fixed
   RR.append(-V[sub].sum(axis=0));b=np.r_[b,-10*sub.sum()]
  AA=np.vstack((AA,RR));ids=np.r_[ids,np.arange(2*len(ii)+1,2*len(ii)+1+n)]
 delta=np.array([n//2*(n-n//2)-int(w).bit_count()*(n-int(w).bit_count())for w in W],dtype=np.int64);AA=np.vstack((AA,delta));b=np.r_[b,14];ids=np.r_[ids,2*len(ii)]
 if not nn:closed+=1;continue
 sol=linprog(np.r_[np.zeros(nn),1.],A_ub=np.column_stack((AA,-np.ones(len(b)))),b_ub=b,A_eq=np.r_[np.ones(nn),0][None,:],b_eq=[21],bounds=(0,None),method=method);assert sol.success
 y=np.maximum(0,np.rint(-sol.ineqlin.marginals*10000000)).astype(np.int64);gap=21*int((y@AA).min())-int(y@b)
 if gap>0:closed+=1;out.append(idx)
print(mode,method,'closed',closed,'of',lim,'sec',time.time()-start,'ids',out if lim<=100 else out[:10])
