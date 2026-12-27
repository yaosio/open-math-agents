# Exact separating inequalities from a primal minimum-violation LP.
# Optional C7 saturation: all nonedges of a 7-cycle have distance exactly 10.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import json,sys,time
p=Path(sys.argv[1]);patterns=Path(sys.argv[2]);tag=sys.argv[3];limit=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
lines=p.read_bytes().splitlines();certs=[];opens=[];start=time.time()
startidx=int(sys.argv[5]) if len(sys.argv)>5 else 0
sel=set(json.loads(Path(sys.argv[6]).read_text())) if len(sys.argv)>6 else None
for raw in patterns.read_text().splitlines()[startidx:startidx+limit]:
 if sel is not None and int(raw.split()[0]) not in sel:continue
 vals=list(map(int,raw.split()));idx,nn=vals[:2];W=np.array(vals[2:],dtype=np.int64);assert nn==len(W)
 l=lines[idx];n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)]
 A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 fixed=(A@A)>0
 ii,jj=np.triu_indices(n,1);lo=np.where(A[ii,jj],16,10);hi=np.where((A[ii,jj]>0)|fixed[ii,jj],lo,14)
 if not len(W):certs.append((idx,[],1));continue
 V=((W[None,:]>>ii[:,None])^(W[None,:]>>jj[:,None]))&1
 AA=np.empty((2*len(ii),nn),dtype=np.int64);AA[::2]=V;AA[1::2]=-V
 b=np.empty(2*len(ii),dtype=np.int64);b[::2]=hi;b[1::2]=-lo
 E=np.array([10-min(int(w).bit_count(),21-int(w).bit_count()) for w in W],dtype=np.int64)
 AA=np.vstack((AA,*[E*(E+1)-2*np.maximum(E-v,0) for v in range(4)]));b=np.r_[b,8,14,20,26]
 r=linprog(np.r_[np.zeros(nn),1.],A_ub=np.column_stack((AA,-np.ones(len(b)))),b_ub=b,A_eq=np.r_[np.ones(nn),0][None,:],b_eq=[21],bounds=(0,None),method='highs');assert r.success
 y=np.maximum(0,np.rint(-r.ineqlin.marginals*10000000)).astype(np.int64);gap=21*int((y@AA).min())-int(y@b)
 if gap>0:certs.append((idx,[(i,int(c))for i,c in enumerate(y)if c],gap))
 else:opens.append(idx)
 if (len(certs)+len(opens))%500==0:print('idx',idx,'closed',len(certs),'open',len(opens),'seconds',round(time.time()-start,3),flush=True)
print('DONE',tag,'closed',len(certs),'open',len(opens),'ids',opens[:100],'seconds',round(time.time()-start,3),flush=True)
Path(f'a21-binary-code/experiments/column-lp-certs-{tag}.json').write_text(json.dumps(certs));Path(f'a21-binary-code/experiments/column-lp-open-{tag}.json').write_text(json.dumps(opens))

