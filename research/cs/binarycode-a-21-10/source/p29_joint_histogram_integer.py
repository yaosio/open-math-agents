# Exact joint 23-singleton histogram proof for r1/p29/q13..15.
import numpy as np,json,sys,time
from pathlib import Path
from scipy.optimize import linprog
path=sys.argv[1];idx=int(sys.argv[2]);patterns=sys.argv[3];nodecap=int(sys.argv[4])if len(sys.argv)>4 else 1000;tag=sys.argv[5]if len(sys.argv)>5 else Path(path).stem
g=Path(path).read_bytes().splitlines()[idx];n=23;A=np.zeros((n,n),dtype=np.int64);k=0
for j in range(1,21):
 for i in range(j):
  A[i,j]=A[j,i]=((g[1+k//6]-63)>>(5-k%6))&1;k+=1
row=next(tuple(map(int,l.split()))for l in Path(patterns).read_text().splitlines()if int(l.split()[0])==idx)
W=sorted({b|(e<<21)for w in row[2:]for b in (w,w^((1<<21)-1))for e in range(4)if (b.bit_count()+e.bit_count())%2==0 and 132-(b.bit_count()+e.bit_count())*(23-b.bit_count()-e.bit_count())<=8})
A2=A@A;allowed=[(i,j)for i in range(n)for j in range(i+1,n)if not A[i,j] and not A2[i,j] and (i,j)!=(21,22)];aid={x:i for i,x in enumerate(allowed)};m=len(W);h=len(allowed);d=m+3*h+2;AA=[];bb=[]
AA.append([1]*m+[0]*(3*h+2));bb.append(21)
for k in range(h):
 a=[0]*d;a[m+k]=a[m+h+k]=a[m+2*h+k]=1;AA.append(a);bb.append(1)
a=[0]*d
for k in range(h):a[m+h+k]=1
a[-2]=-1;AA.append(a);bb.append(13)
a=[0]*d
for k in range(h):a[m+k]=1;a[m+h+k]=2
a[-1]=1;AA.append(a);bb.append(30)
for i in range(n):
 for j in range(i+1,n):
  a=[((w>>i)^(w>>j))&1 for w in W]+[0]*(3*h+2)
  if (i,j) in aid:k=aid[i,j];a[m+k]=-2;a[m+h+k]=-4
  AA.append(a);bb.append(18 if (i,j)==(21,22) else 16 if A[i,j]else 10)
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
 t=int(np.floor(r.x[j]));assert lo[j]<=t<hi[j];hh=hi.copy();hh[j]=t;ll=lo.copy();ll[j]=t+1
 if nodes%20==0:print('nodes',nodes,'depth',depth,'certs',len(cert),'seconds',round(time.time()-start,2),flush=True)
 res=dfs(lo.copy(),hh,depth+1)
 if res!='closed':return res
 return dfs(ll,hi.copy(),depth+1)
print('joint columns',m,'optional pairs',h,'vars',d,flush=True)
res=dfs([0]*d,[21]*m+[1]*(3*h)+[h,30],0);print('DONE',idx,res,'nodes',nodes,'depth',maxdepth,'certs',len(cert),'seconds',time.time()-start,flush=True)
Path(f'a21-binary-code/experiments/p29-joint-int-{tag}-{idx}.json').write_text(json.dumps({'result':res,'patterns':W,'certs':cert,'solution':solution}))
