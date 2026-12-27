# Exact certificate of exclusion against arbitrary extra d12/d14 edges with
# sum(e) budget B: choose PSD multiplier P=sum w uu^T from sampled vectors.
# LP/eigensolver propose witnesses; final inequality all integer.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import sys
path=sys.argv[1]if len(sys.argv)>1 else 'a21-binary-code/experiments/t12-d16-graphs.g6';budget=int(sys.argv[2])if len(sys.argv)>2 else 6
closed=0;state=[]
for g,l in enumerate(Path(path).read_bytes().splitlines()):
 n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 M=20*np.eye(n,dtype=np.int64)+np.ones((n,n),dtype=np.int64)-12*A;A2=A@A;allowed=[(i,j)for i in range(n)for j in range(i+1,n)if not A[i,j]and not A2[i,j]];a,b=map(np.array,zip(*allowed));w,V=np.linalg.eigh(M.astype(float));vv=V[:,w<0].T
 # Add normalized pair sums and differences of negative eigenvectors; any PSD
 # mix is still a valid exact test. Could also add directions from top positive eigs.
 extra=[(v+s*u)/np.sqrt(2)for i,v in enumerate(vv)for u in vv[:i]for s in (-1,1)];vv=np.vstack([vv,*extra]) if extra else vv
 U=np.rint(vv*1000000).astype(np.int64);gain=-8*U[:,a]*U[:,b];neg=-np.sum((U@M)*U,axis=1);scale=1e12
 # Max -Tr(PM)−B z, constraints z>=max edge gain.
 N=len(U);c=np.r_[-neg/scale,budget];ineq=np.column_stack((gain.T/scale,-np.ones(len(a))));eq=np.r_[np.ones(N),0][None,:];r=linprog(c,A_ub=ineq,b_ub=np.zeros(len(a)),A_eq=eq,b_eq=[1],bounds=[(0,None)]*(N+1),method='highs');assert r.success
 co=[max(0,round(x*1000000))for x in r.x[:-1]]
 negexact=sum(int(a)*int(b)for a,b in zip(co,neg));gx=[sum(int(a)*int(b)for a,b in zip(co,gain[:,j]))for j in range(gain.shape[1])];largest=max(0,max(gx));margin=negexact-budget*largest
 if margin>0:closed+=1;state.append((g,co,U.tolist(),margin));print(g,'closed','margin',margin,flush=True)
 else:print(g,'open','LP',-r.fun,flush=True)
print('closed',closed,'of',g+1)
import json
Path('a21-binary-code/experiments/gram-dual-certs-'+str(budget)+'.json').write_text(json.dumps(state))
