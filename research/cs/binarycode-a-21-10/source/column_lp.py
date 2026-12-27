# Fractional relaxation of actual coordinate cut multiplicities. Exact Farkas
# certificates verified even if numerical LP rounding perturbs equalities.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import json,sys,time
p=Path(sys.argv[1]);patterns=Path(sys.argv[2]);tag=sys.argv[3] if len(sys.argv)>3 else p.stem;lines=p.read_bytes().splitlines();certs=[];opens=[];closed=0;start=time.time()
for raw in patterns.read_text().splitlines():
 vals=list(map(int,raw.split()));idx,nn=vals[:2];W=vals[2:];assert nn==len(W);l=lines[idx];n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 A2=A@A;ps=[(i,j)for i in range(n)for j in range(i+1,n)];aa=[];bb=[]
 if not W:closed+=1;certs.append((idx,[],1));continue
 for i,j in ps:
  v=np.array([((w>>i)^(w>>j))&1 for w in W],dtype=np.int64);lo=16 if A[i,j] else 10;hi=lo if A[i,j] or A2[i,j] else 14
  aa.append(v);bb.append(hi);aa.append(-v);bb.append(-lo)
 AA=np.stack(aa);b=np.array(bb,dtype=np.int64);m=len(b)
 # Maximize 21*t-b*y, y≥0,sum y=1,t<=min A^T y.
 C=np.column_stack((-AA.T,np.ones(len(W))));r=linprog(np.r_[b,-21],A_ub=C,b_ub=np.zeros(len(W)),A_eq=np.r_[np.ones(m),0][None,:],b_eq=[1],bounds=[(0,None)]*m+[(None,None)],method='highs');assert r.success
 y=np.maximum(0,np.rint(r.x[:m]*10000000)).astype(np.int64);gap=21*int((y@AA).min())-int(y@b)
 if gap>0:certs.append((idx,[(i,int(c))for i,c in enumerate(y)if c],gap));closed+=1
 else:opens.append(idx)
 if (closed+len(opens))%100==0 or len(lines)==1:print('idx',idx,'closed',closed,'open',len(opens),'seconds',round(time.time()-start,3),flush=True)
print('DONE',tag,'closed',closed,'open',len(opens),'ids',opens[:100],'seconds',round(time.time()-start,3),flush=True)
Path(f'a21-binary-code/experiments/column-lp-certs-{tag}.json').write_text(json.dumps(certs));Path(f'a21-binary-code/experiments/column-lp-open-{tag}.json').write_text(json.dumps(opens))
