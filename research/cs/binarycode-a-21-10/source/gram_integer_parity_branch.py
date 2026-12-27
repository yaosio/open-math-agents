# Exact integer branch-and-bound using PSD cutting-plane dual exclusions.
# All negative-margin rejections use integer rank-one vector witnesses.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
from collections import Counter
import sys,json,time
path=sys.argv[1];idx=int(sys.argv[2]);budget=int(sys.argv[3]);nodecap=int(sys.argv[4])if len(sys.argv)>4 else 20000
l=Path(path).read_bytes().splitlines()[idx];n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=np.int64);k=0
for j in range(1,n):
 for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
M=20*np.eye(n,dtype=np.int64)+np.ones((n,n),dtype=np.int64)-12*A;A2=A@A;allowed=[(i,j)for i in range(n)for j in range(i+1,n)if not A[i,j]and not A2[i,j]];a,b=map(np.array,zip(*allowed));m=len(a);w,v=np.linalg.eigh(M.astype(float));U=[np.rint(v[:,i]*1000000).astype(np.int64)for i in range(n)if w[i]<0];seen={u.tobytes()for u in U};threshold=[0]*len(U);rng=np.random.default_rng(123456);start=time.time();nodes=0;counts=Counter();cert=[];maxdepth=0;solution=None

def dfs(lo,hi,depth):
 global nodes,maxdepth,solution
 nodes+=1;maxdepth=max(maxdepth,depth)
 if nodes>nodecap:return 'cap'
 if sum(lo)>budget:counts['budget']+=1;return 'closed'
 for it in range(100):
  UU=np.array(U);scale=1e12;lhs=8*UU[:,a]*UU[:,b];rhs=np.sum((UU@M)*UU,axis=1)-np.array(threshold,dtype=np.int64)
  AB=np.vstack([np.r_[np.ones(m),0],np.column_stack((lhs/scale,np.ones(len(U))))]);bb=np.r_[budget,rhs/scale]
  sol=linprog(np.r_[np.zeros(m),-1.],A_ub=AB,b_ub=bb,bounds=list(zip(lo,hi))+[(None,None)],method='highs');assert sol.success,sol.message
  coef=[max(0,round(-z*1000000))for z in sol.ineqlin.marginals[1:]]
  if any(coef):
   neg=-sum(int(c)*int(r)for c,r in zip(coef,rhs));gains=[-sum(int(c)*int(lhs[i,j])for i,c in enumerate(coef))for j in range(m)]
   gain=sum(g*int(x)for g,x in zip(gains,lo));rem=budget-sum(lo)
   for j in sorted(range(m),key=lambda j:gains[j],reverse=True):
    if gains[j]<=0 or rem<=0:break
    extra=min(rem,hi[j]-lo[j]);gain+=gains[j]*extra;rem-=extra
   margin=neg-gain
   if margin>0:
    cert.append((lo,hi,[(i,c)for i,c in enumerate(coef)if c],margin));counts['dual']+=1;return 'closed'
  C=M.astype(float);C[a,b]-=4*sol.x[:m];C[b,a]-=4*sol.x[:m];ws,Vs=np.linalg.eigh(C)
  if ws[0]>=-1e-8:
   # Actual sign matrix implies odd-sum integer vector has squared norm >=21.
   cand=[]
   for i in range(min(6,n)):
    for sc in np.arange(.5,12,.25):cand.append(np.rint(Vs[:,i]*sc).astype(np.int64))
   cand.extend(np.rint(rng.normal(0,4,(8000,min(5,n)))@Vs[:,:min(5,n)].T).astype(np.int64))
   cv=np.array(cand);values=np.sum((cv@C)*cv,axis=1);odd=(cv.sum(axis=1)%2)!=0;bad=np.flatnonzero(odd&(values<21-1e-7));new=0
   for j in sorted(bad,key=lambda j:values[j])[:32]:
    uv=cv[j]*1000000
    if uv.tobytes()not in seen:U.append(uv);threshold.append(21000000000000);seen.add(uv.tobytes());new+=1
   if new:counts['oddCuts']+=new;continue
   break
  new=0
  for j in range(min(n,4)):
   if ws[j]>=-1e-8:break
   uv=np.rint(Vs[:,j]*1000000).astype(np.int64)
   if uv.tobytes()not in seen:U.append(uv);threshold.append(0);seen.add(uv.tobytes());new+=1
  if not new:return 'unresolved'
 else:return 'unresolved'
 frac=np.abs(sol.x[:m]-np.rint(sol.x[:m]));j=int(np.argmax(frac))
 if frac[j]<1e-7:
  solution=[int(round(x))for x in sol.x[:m]];return 'integer relaxed PSD'
 low=int(np.floor(sol.x[j]));assert lo[j]<=low<hi[j]
 # Branch on actual integer interval, exhaustive.
 h=hi.copy();h[j]=low;l=lo.copy();l[j]=low+1
 if nodes%100==0:print('nodes',nodes,'depth',depth,'U',len(U),'counts',dict(counts),'seconds',round(time.time()-start,2),flush=True)
 x=dfs(lo.copy(),h,depth+1)
 if x!='closed':return x
 return dfs(l,hi.copy(),depth+1)
res=dfs([0]*m,[2]*m,0);print('DONE graph',idx,res,'nodes',nodes,'maxdepth',maxdepth,'vectors',len(U),'counts',dict(counts),'seconds',time.time()-start,flush=True)
Path(f'a21-binary-code/experiments/gram-parity-branch-{idx}-B{budget}.json').write_text(json.dumps({'result':res,'vectors':[u.tolist()for u in U],'thresholds':threshold,'certs':cert,'solution':solution}))
