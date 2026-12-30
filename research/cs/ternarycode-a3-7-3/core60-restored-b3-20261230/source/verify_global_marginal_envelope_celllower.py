"""Independent replay of pair tables and seven-coordinate envelope."""
import sys,itertools,numpy as np
from pathlib import Path
T=[];M=[];pairs={};env={}
for l in Path(sys.argv[1]).read_text().splitlines():
 t,*x=l.split();v=list(map(int,x))
 if t=='type':i,*r,a=v;assert i==len(T);T.append(r);M.append(a)
 elif t=='pair':i,j,l,h=v;pairs[i,j]=(l,h)
 elif t=='bound':b,l,h=v;env[b]=(l,h)
assert T==[[a,b,100-a-b] for a in range(26,39) for b in range(a,39) if b<=100-a-b<=38]
assert all(sum(x*x for x in t)==m for t,m in zip(T,M))
N=len(T);L=np.full((N,N),10**9,dtype=np.int64);H=np.full((N,N),-1,dtype=np.int64);checked=0
# Independently enumerate four free entries of each 3x3 table as a
# vectorized Cartesian product. Other five entries are determined.
for i,r in enumerate(T):
 for j in range(i,N):
  c=T[j];U=np.minimum(18,np.array(r)[:,None]+np.array(c)[None,:]-46)
  if U.min()<0:continue
  A=np.indices(tuple(int(U[a,b])+1 for a,b in ((0,0),(0,1),(1,0),(1,1)))).reshape(4,-1)
  a,b,d,e=A;f0=r[0]-a-b;f1=r[1]-d-e;g=c[0]-a-d;h=c[1]-b-e;k=r[2]-g-h
  T9=np.array([a,b,f0,d,e,f1,g,h,k]);LOW=np.maximum(0,np.maximum(np.array(r)[:,None]-33,np.array(c)[None,:]-33));ok=np.all((T9>=LOW.reshape(9,1))&(T9<=U.reshape(9,1)),axis=0)
  z=(T9[:,ok]**2).sum(0)
  lo=int(z.min()) if len(z) else 10**9;hi=int(z.max()) if len(z) else -1
  assert (lo,hi)==pairs[i,j],(i,j,lo,hi,pairs[i,j]);checked+=len(z);L[i,j]=L[j,i]=lo;H[i,j]=H[j,i]=hi
print('pair tables',checked)
A=np.array(M,dtype=np.int64);out={};comb=itertools.combinations_with_replacement(range(N),7);count=0;ij=np.array(list(itertools.combinations(range(7),2)))
while True:
 chunk=np.array(list(itertools.islice(comb,50000)),dtype=np.int64)
 if not len(chunk):break
 left=chunk[:,ij[:,0]];right=chunk[:,ij[:,1]];u=H[left,right];ok=(u>=0).all(1);chunk=chunk[ok];left=left[ok];right=right[ok];u=u[ok];count+=len(chunk)
 b1=(A[chunk].sum(1)-700)//2;l=(L[left,right].sum(1)-2100)//2;h=(u.sum(1)-2100)//2
 for b in np.unique(b1):
  mask=b1==b;v=(int(l[mask].min()),int(h[mask].max()))
  if b in out:out[b]=(min(out[b][0],v[0]),max(out[b][1],v[1]))
  else:out[b]=v
assert out==env
print('verified',len(out),'B1 values;',count,'type multisets')
