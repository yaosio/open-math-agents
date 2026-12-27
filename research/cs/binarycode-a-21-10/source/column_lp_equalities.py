# Exact separating inequalities from a primal minimum-violation LP.
# Optional C7 saturation: all nonedges of a 7-cycle have distance exactly 10.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import json,sys,time
p=Path(sys.argv[1]);patterns=Path(sys.argv[2]);tag=sys.argv[3];limit=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
lines=p.read_bytes().splitlines();certs=[];opens=[];start=time.time()
for raw in patterns.read_text().splitlines()[:limit]:
 vals=list(map(int,raw.split()));idx,nn=vals[:2];W=np.array(vals[2:],dtype=np.int64);assert nn==len(W)
 l=lines[idx];n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)]
 A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 fixed=(A@A)>0;adj=[list(np.flatnonzero(A[i]))for i in range(n)]
 def dfs(r,path):
  if len(path)==7:
   if A[path[-1],r]:
    for i in path:
     for j in path:fixed[i,j]=True
   return
  for j in adj[path[-1]]:
   if j>r and j not in path:dfs(r,path+[j])
 for r in range(n):dfs(r,[r])
 ps=[(i,j)for i in range(n)for j in range(i+1,n)];aa=[];bb=[]
 if not len(W):certs.append((idx,[],1));continue
 for i,j in ps:
  v=((W>>i)^(W>>j))&1;lo=16 if A[i,j] else 10;hi=lo if A[i,j] or fixed[i,j] else 14
  if hi==lo:aa.extend((v,-v));bb.extend((hi,-lo))
  else:aa.extend((v*0,v*0));bb.extend((0,0))
 AA=np.stack(aa);b=np.array(bb,dtype=np.int64)
 r=linprog(np.r_[np.zeros(nn),1.],A_ub=np.column_stack((AA,-np.ones(len(b)))),b_ub=b,A_eq=np.r_[np.ones(nn),0][None,:],b_eq=[21],bounds=(0,None),method='highs');assert r.success
 y=np.maximum(0,np.rint(-r.ineqlin.marginals*10000000)).astype(np.int64);gap=21*int((y@AA).min())-int(y@b)
 if gap>0:certs.append((idx,[(i,int(c))for i,c in enumerate(y)if c],gap))
 else:opens.append(idx)
 if (len(certs)+len(opens))%500==0:print('idx',idx,'closed',len(certs),'open',len(opens),'seconds',round(time.time()-start,3),flush=True)
print('DONE',tag,'closed',len(certs),'open',len(opens),'ids',opens[:100],'seconds',round(time.time()-start,3),flush=True)
Path(f'a21-binary-code/experiments/column-lp-certs-{tag}.json').write_text(json.dumps(certs));Path(f'a21-binary-code/experiments/column-lp-open-{tag}.json').write_text(json.dumps(opens))
