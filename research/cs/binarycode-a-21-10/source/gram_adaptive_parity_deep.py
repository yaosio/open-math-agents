# Cutting-plane PSD feasibility relaxation over bounded extra-edge weights.
# Every exclusion has an exact PSD dual witness, positive weighted sum of
# integer rank-one matrices. Floating LP/eigensolver only proposes vectors.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
from collections import Counter
import sys,json,time
path=sys.argv[1];budget=int(sys.argv[2]);maxiter=int(sys.argv[3])if len(sys.argv)>3 else 30;skipfile=sys.argv[4]if len(sys.argv)>4 else '';skip={int(x[0])for x in json.loads(Path(skipfile).read_text())}if skipfile else set();tag=Path(path).stem
certs=[];out=Counter();start=time.time()
for idx,l in enumerate(Path(path).read_bytes().splitlines()):
 if idx in skip:continue
 n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 M=20*np.eye(n,dtype=np.int64)+np.ones((n,n),dtype=np.int64)-12*A;A2=A@A;allowed=[(i,j)for i in range(n)for j in range(i+1,n)if not A[i,j]and not A2[i,j]];a,b=map(np.array,zip(*allowed));m=len(a);w,v=np.linalg.eigh(M.astype(float));U=[np.rint(v[:,i]*1000000).astype(np.int64)for i in range(n)if w[i]<0];seen={u.tobytes()for u in U};threshold=[0]*len(U);rng=np.random.default_rng(123456);found=False
 if not U:out['relaxed PSD']+=1;continue
 for it in range(maxiter):
  UU=np.array(U);scale=1e12
  lhs=8*UU[:,a]*UU[:,b];rhs=np.sum((UU@M)*UU,axis=1)-np.array(threshold,dtype=np.int64)
  # maximize t under u^T M u -8*sum x_e u_i u_j >= t
  AB=np.vstack([np.r_[np.ones(m),0],np.column_stack((lhs/scale,np.ones(len(U))))]);bb=np.r_[budget,rhs/scale]
  sol=linprog(np.r_[np.zeros(m),-1.],A_ub=AB,b_ub=bb,bounds=[(0,2)]*m+[(None,None)],method='highs');assert sol.success
  # Exact valid upper bound on projected gain under 0<=x<=2, sum<=budget.
  coef=[max(0,round(-z*1000000))for z in sol.ineqlin.marginals[1:]]
  if any(coef):
   neg=-sum(int(c)*int(r)for c,r in zip(coef,rhs));gains=sorted((max(0,-sum(int(c)*int(lhs[i,j])for i,c in enumerate(coef)))for j in range(m)),reverse=True)
   gain=sum(2*x for x in gains[:budget//2])+(gains[budget//2]if budget%2 and budget//2<len(gains)else 0);margin=neg-gain
   if margin>0:
    certs.append((idx,coef,[x.tolist()for x in U],threshold,margin));out['closed']+=1;found=True;break
  # Add directions violated by current fractional assignment.
  C=M.astype(float);C[a,b]-=4*sol.x[:m];C[b,a]-=4*sol.x[:m];ws,Vs=np.linalg.eigh(C)
  if True:
   cand=[]
   for i in range(min(6,n)):
    for sc in np.arange(.5,12,.25):cand.append(np.rint(Vs[:,i]*sc).astype(np.int64))
   cand.extend(np.rint(rng.normal(0,4,(2000,min(5,n)))@Vs[:,:min(5,n)].T).astype(np.int64));cv=np.array(cand);values=np.sum((cv@C)*cv,axis=1);odd=cv.sum(axis=1)%2!=0;bad=np.flatnonzero(odd&(values<21-1e-7));new=0
   for j in sorted(bad,key=lambda j:values[j])[:24]:
    uv=cv[j]*1000000
    if uv.tobytes()not in seen:U.append(uv);threshold.append(21000000000000);seen.add(uv.tobytes());new+=1
   if new:continue
   if ws[0]>=-1e-8:out['relaxed PSD']+=1;found=True;break
  new=0
  for j in range(min(n,4)):
   if ws[j]>=-1e-8:break
   uv=np.rint(Vs[:,j]*1000000).astype(np.int64)
   if uv.tobytes()not in seen:U.append(uv);threshold.append(0);seen.add(uv.tobytes());new+=1
  if not new:break
 if not found:out['unresolved']+=1
 if (idx+1)%25==0:print('index',idx+1,'counts',dict(out),'seconds',round(time.time()-start,2),flush=True)
print('DONE',dict(out),'skip',len(skip),'seconds',round(time.time()-start,2),flush=True)
Path(f'a21-binary-code/experiments/gram-adaptive-parity-deep-certs-{tag}-B{budget}.json').write_text(json.dumps(certs))
