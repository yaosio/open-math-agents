"""Independent vectorized 4-free-entry marginal table replay and 7-type enumeration."""
import itertools,numpy as np,sys
from pathlib import Path
T=[[a,b,100-a-b] for a in range(26,39) for b in range(a,39) if b<=100-a-b<=38];M=np.array([sum(v*v for v in q) for q in T]);DE=np.array([sum(max(0,v-33) for v in q) for q in T]);SL=np.array([-3,-2,-1,0,1,2,3,4,5,6]);K=len(SL);E={};ER={};lo=np.full((2,19),10**6,dtype=np.int64);hi=np.full((2,19),-1,dtype=np.int64)
for l in Path(sys.argv[1]).read_text().splitlines():
 t,*x=l.split();v=list(map(int,x))
 if t=='slice':k,p,a,b=v;lo[k,p]=a;hi[k,p]=b
 elif t=='bound':n,s,a,b=v;E[n,s]=(a,b)
 elif t=='R':n,r,a,b=v;ER[n]=(r,a,b)
for k in range(2):
 for p in range(19):
  v=[sum(t*(t-1)//2 for t in a) for a in itertools.product(range(k,9),repeat=3) if sum(a)==p and all(p-t<=12 for t in a) and all(t<7 or p<=18-t for t in a)]
  assert ((min(v),max(v)) if v else (1000000,-1))==(lo[k,p],hi[k,p])
N=len(T);L=np.full((N,N,K),10**9,dtype=np.int64);H=np.full((N,N,K),-10**9,dtype=np.int64);Plo=np.full((N,N),10**9,dtype=np.int64);Phi=np.full((N,N),-1,dtype=np.int64);count=0
for i,r in enumerate(T):
 for j in range(i,N):
  c=T[j];U=np.minimum(18,np.array(r)[:,None]+np.array(c)[None,:]-46);D=np.maximum(0,np.maximum(np.array(r)[:,None]-33,np.array(c)[None,:]-33));F=((np.array(r)[:,None]>=36)|(np.array(c)[None,:]>=36)).astype(int).reshape(9,1)
  a,b,d,e=np.indices(tuple(int(U[a,b])+1 for a,b in ((0,0),(0,1),(1,0),(1,1)))).reshape(4,-1);f0=r[0]-a-b;f1=r[1]-d-e;g=c[0]-a-d;h=c[1]-b-e;k=r[2]-g-h
  Q=np.array([a,b,f0,d,e,f1,g,h,k]);ok=np.all((Q>=D.reshape(9,1))&(Q<=U.reshape(9,1)),axis=0);Q=Q[:,ok];Q=Q[:,np.all(hi[F,Q]>=0,axis=0)];count+=Q.shape[1]
  if not Q.shape[1]:continue
  B=(Q*(Q-1)//2).sum(0);l=3*lo[F,Q].sum(0);h=3*hi[F,Q].sum(0);Plo[i,j]=Plo[j,i]=B.min();Phi[i,j]=Phi[j,i]=B.max();L[i,j]=L[j,i]=(l[:,None]-B[:,None]*SL).min(0);H[i,j]=H[j,i]=(h[:,None]-B[:,None]*SL).max(0)
print('tables',count,flush=True);out={};other={};comb=itertools.combinations_with_replacement(range(N),7);count=0;ij=np.array(list(itertools.combinations(range(7),2)))
while True:
 chunk=np.array(list(itertools.islice(comb,5000)),dtype=np.int64)
 if not len(chunk):break
 left=chunk[:,ij[:,0]];right=chunk[:,ij[:,1]];ok=(Phi[left,right]>=0).all(1);chunk=chunk[ok];left=left[ok];right=right[ok];count+=len(chunk)
 b1=(M[chunk].sum(1)-700)//2;dl=np.sort(DE[chunk],axis=1);R=np.maximum(2,np.maximum(dl[:,-2],(dl[:,:-1].sum(1)+2)//3));pl=Plo[left,right].sum(1);ph=Phi[left,right].sum(1);l=5*L[left,right].sum(1);h=5*H[left,right].sum(1);l=np.maximum(l,9*(4830+R[:,None])-5*SL[None,:]*np.where(SL[None,:]>=0,ph[:,None],pl[:,None]));
 for b in np.unique(b1):
  mask=b1==b;v=(l[mask].min(0),h[mask].max(0));w=(R[mask].min(),pl[mask].min(),ph[mask].max())
  if b in out:out[b]=(np.minimum(out[b][0],v[0]),np.maximum(out[b][1],v[1]));other[b]=(min(other[b][0],w[0]),min(other[b][1],w[1]),max(other[b][2],w[2]))
  else:out[b]=v;other[b]=w
assert {(int(b),int(s)):(int(l),int(h)) for b,(ls,hs) in out.items() for s,l,h in zip(SL,ls,hs)}==E;assert other==ER
print('verified',len(out),'B1 values',K,'slopes',count,'multisets and all R/B2 bounds')
