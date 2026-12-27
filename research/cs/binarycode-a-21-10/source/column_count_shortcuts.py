# Cheap exact cut-sum test: any selected collection of pair distances
# is a weighted sum of actual coordinate cuts. Check extreme sums first.
from pathlib import Path
import numpy as np,time,sys
p=Path(sys.argv[1]);pat=Path(sys.argv[2]);start=time.time();counts=[0]*5;closed=[]
graphs=p.read_bytes().splitlines()
for raw in pat.read_text().splitlines():
 v=list(map(int,raw.split()));idx,nn=v[:2];W=np.array(v[2:],dtype=np.int64);l=graphs[idx];n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)]
 A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 ii,jj=np.triu_indices(n,1);E=A[ii,jj]>0;D=(A@A)[ii,jj]>0
 V=((W[None,:]>>ii[:,None])^(W[None,:]>>jj[:,None]))&1
 # 16-distance edges, forced-10 neighbors, and their complements
 groups=[(E,16*sum(E)),(D,10*sum(D)),(E|D,16*sum(E)+10*sum(D)),(~(E|D),10*sum(~(E|D)))]
 for z,(mask,need) in enumerate(groups):
  vals=V[mask].sum(axis=0);lo=21*vals.min();hi=21*vals.max()
  if hi<need or (z!=3 and lo>need):counts[z]+=1;closed.append((idx,z,int(lo),int(hi),int(need)));break
 else:counts[4]+=1
 if (idx+1)%5000==0:print(idx,counts,time.time()-start,flush=True)
print('DONE',counts,time.time()-start,flush=True)
