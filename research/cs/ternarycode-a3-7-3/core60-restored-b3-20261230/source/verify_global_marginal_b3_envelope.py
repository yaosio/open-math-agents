"""Independent vectorized replay of B3 marginal moment envelope."""
import itertools,numpy as np,sys
from pathlib import Path
T=[[a,b,100-a-b] for a in range(26,39) for b in range(a,39) if b<=100-a-b<=38];M=[sum(v*v for v in q) for q in T]
SL=np.array([-3,-2,-1,0,1,2,3,4,5,6]);K=len(SL);E={};lo=[];hi=[]
for l in Path(sys.argv[1]).read_text().splitlines():
 t,*x=l.split();v=list(map(int,x))
 if t=='slice':
  p,a,b=v;assert p==len(lo);lo.append(a);hi.append(b)
 elif t=='bound':
  n,s,a,b=v;E[n,s]=(a,b)
assert len(lo)==19 and len(hi)==19
for p in range(19):
 v=[sum(t*(t-1)//2 for t in a) for a in itertools.product(range(10),repeat=3) if sum(a)==p and all(p-t<=12 for t in a) and all(t<7 or p<=18-t for t in a)]
 assert (min(v),max(v))==(lo[p],hi[p])
LO=np.array(lo);HI=np.array(hi);N=len(T);L=np.full((N,N,K),10**9,dtype=np.int64);H=np.full((N,N,K),-10**9,dtype=np.int64);count=0
for i,r in enumerate(T):
 for j in range(i,N):
  c=T[j];U=np.minimum(18,np.array(r)[:,None]+np.array(c)[None,:]-46);D=np.maximum(0,np.maximum(np.array(r)[:,None]-33,np.array(c)[None,:]-33))
  A=np.indices(tuple(int(U[a,b])+1 for a,b in ((0,0),(0,1),(1,0),(1,1)))).reshape(4,-1)
  a,b,d,e=A;f0=r[0]-a-b;f1=r[1]-d-e;g=c[0]-a-d;h=c[1]-b-e;k=r[2]-g-h
  T9=np.array([a,b,f0,d,e,f1,g,h,k]);ok=np.all((T9>=D.reshape(9,1))&(T9<=U.reshape(9,1)),axis=0);T9=T9[:,ok]
  count+=T9.shape[1]
  if not T9.shape[1]:continue
  B=(T9*(T9-1)//2).sum(0);l=3*LO[T9].sum(0);h=3*HI[T9].sum(0)
  L[i,j]=L[j,i]=(l[:,None]-B[:,None]*SL).min(0);H[i,j]=H[j,i]=(h[:,None]-B[:,None]*SL).max(0)
print('tables',count)
A=np.array(M,dtype=np.int64);out={};comb=itertools.combinations_with_replacement(range(N),7);count=0;ij=np.array(list(itertools.combinations(range(7),2)))
while True:
 chunk=np.array(list(itertools.islice(comb,5000)),dtype=np.int64)
 if not len(chunk):break
 left=chunk[:,ij[:,0]];right=chunk[:,ij[:,1]]
 ok=(H[left,right,0]>-1000000).all(1);chunk=chunk[ok];left=left[ok];right=right[ok];count+=len(chunk)
 b1=(A[chunk].sum(1)-700)//2;l=L[left,right].sum(1);h=H[left,right].sum(1)
 for b in np.unique(b1):
  mask=b1==b;v=(l[mask].min(0),h[mask].max(0))
  if b in out:out[b]=(np.minimum(out[b][0],v[0]),np.maximum(out[b][1],v[1]))
  else:out[b]=v
assert {(int(b),int(s)):(int(l),int(h)) for b,(ls,hs) in out.items() for s,l,h in zip(SL,ls,hs)}==E
print('verified',len(out),'B1 values',K,'slopes',count,'multisets')
