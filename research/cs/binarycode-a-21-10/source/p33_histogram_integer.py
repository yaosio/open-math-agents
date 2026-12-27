# Exact branch proof of infeasibility for integer column multipliers and even
# distances. LP proposes a separating linear combination, verified by integer
# box bounds, and fractional branching exhaustively partitions integer box.
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import json,sys,time
path=sys.argv[1];idx=int(sys.argv[2]);patterns=sys.argv[3];nodecap=int(sys.argv[4])if len(sys.argv)>4 else 10000;tag=Path(path).stem
l=Path(path).read_bytes().splitlines()[idx];n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=np.int64);k=0
for j in range(1,n):
 for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
row=next(tuple(map(int,l.split()))for l in Path(patterns).read_text().splitlines()if int(l.split()[0])==idx);W=list(row[2:]);assert row[1]==len(W);A2=A@A;allowed=[(i,j)for i in range(n)for j in range(i+1,n)if not A[i,j]and not A2[i,j]];aid={x:i for i,x in enumerate(allowed)};m=len(W);h=len(allowed);d=m+3*h+2;AA=[];bb=[]
AA.append([1]*m+[0]*(3*h+2));bb.append(21)
# y12,z14,s<=1 for each optional nonedge, plus global q>=7 and a+2q<=22
for k in range(h):
 a=[0]*d;a[m+k]=a[m+h+k]=a[m+2*h+k]=1;AA.append(a);bb.append(1)
a=[0]*d
for k in range(h):a[m+h+k]=1
a[-2]=-1;AA.append(a);bb.append(7)
a=[0]*d
for k in range(h):a[m+k]=1;a[m+h+k]=2
a[-1]=1;AA.append(a);bb.append(22)
for i in range(n):
 for j in range(i+1,n):
  a=[((w>>i)^(w>>j))&1 for w in W]+[0]*(3*h+2)
  if (i,j) in aid:
   k=aid[i,j];a[m+k]=-2;a[m+h+k]=-4
  AA.append(a);bb.append(16 if A[i,j]else 10)
AA=np.array(AA,dtype=np.int64);bb=np.array(bb,dtype=np.int64);nc=len(bb);LP=np.vstack([np.column_stack((AA,-np.ones(nc))),np.column_stack((-AA,-np.ones(nc)))]);rhs=np.r_[bb,-bb];objective=np.r_[np.zeros(d),1.];nodes=0;cert=[];solution=None;start=time.time();maxdepth=0

def dfs(lo,hi,depth):
 global nodes,maxdepth,solution
 nodes+=1;maxdepth=max(maxdepth,depth)
 if nodes>nodecap:return 'cap'
 r=linprog(objective,A_ub=LP,b_ub=rhs,bounds=list(zip(lo,hi))+[(0,None)],method='highs');assert r.success,r.message
 if r.x[-1]>1e-8:
  alpha=np.rint((r.ineqlin.marginals[:nc]-r.ineqlin.marginals[nc:])*10000000).astype(np.int64);g=alpha@AA;b=int(alpha@bb)
  low=sum(int(v)*(l if v>=0 else h)for v,l,h in zip(g,lo,hi));high=sum(int(v)*(h if v>=0 else l)for v,l,h in zip(g,lo,hi));margin=max(low-b,b-high)
  if margin>0:cert.append((lo,hi,[(i,int(x))for i,x in enumerate(alpha)if x],margin));return 'closed'
  return 'uncertified'
 frac=np.abs(r.x[:d]-np.rint(r.x[:d]));j=int(np.argmax(frac))
 if frac[j]<1e-7:
  solution=np.rint(r.x[:d]).astype(int).tolist();assert np.all(AA@solution==bb);return 'integer solution'
 t=int(np.floor(r.x[j]));assert lo[j]<=t<hi[j];h=hi.copy();h[j]=t;l=lo.copy();l[j]=t+1
 if nodes%100==0:print('nodes',nodes,'depth',depth,'certs',len(cert),'seconds',round(time.time()-start,2),flush=True)
 res=dfs(lo.copy(),h,depth+1)
 if res!='closed':return res
 return dfs(l,hi.copy(),depth+1)
res=dfs([0]*d,[21]*m+[1]*(3*h)+[h,22],0);print('DONE',idx,res,'nodes',nodes,'depth',maxdepth,'certs',len(cert),'seconds',time.time()-start,flush=True)
Path(f'a21-binary-code/experiments/column-int-certs-{tag}-{idx}.json').write_text(json.dumps({'result':res,'patterns':W,'certs':cert,'solution':solution}))

