from pathlib import Path
from itertools import combinations
import sys,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
lines=Path(sys.argv[1]).read_text().splitlines();n,d,M,K=map(int,lines[0].split());W=list(map(int,lines[1].split()))+[int(l.split()[0])for l in lines[2:]];N=len(W)
ids={};row=[];col=[]
for i,w in enumerate(W):
 for T in combinations(range(n),n-d+1):
  p=sum((w>>(2*j)&3)<<(2*k)for k,j in enumerate(T));r=ids.setdefault((T,p),len(ids));row.append(r);col.append(i)
A=coo_matrix((np.ones(len(row)),(row,col)),shape=(len(ids),N)).tocsr();start=time.monotonic()
r=linprog(-np.ones(N),A_ub=A,b_ub=np.ones(A.shape[0]),bounds=(0,1),method='highs',options={'time_limit':30})
print('pool',N,'constraints',A.shape[0],'success',r.success,'bound',-r.fun if r.fun is not None else None,'seconds',time.monotonic()-start,flush=True)
