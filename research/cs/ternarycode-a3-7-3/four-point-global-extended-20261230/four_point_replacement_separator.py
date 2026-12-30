"""Exact-coefficient conditional mixed packing-replacement and balanced swap cuts.
Only violated rows generated at supplied numeric four-point candidate.
For every valid independent T⊂W, replace blockers in W by T ⇒
(use published unconditional mixed-box capacities even in reported mode)
  sum_{y∈W\Gamma(T)} X_y <= U_W-|T|.
For balanced endpoint, selected T replaced by independent U same size with
  different marginal counts needs >=1 additional blocker outside T.
Both valid conditional on any membership of up to 3 anchors.
"""
import numpy as np,sys,time,heapq
from collections import defaultdict
from itertools import product,combinations
from scipy.sparse import csr_matrix,save_npz
from pathlib import Path
M=int(sys.argv[1]);mode=sys.argv[2];cap= int(sys.argv[3]) if len(sys.argv)>3 else 2500
basepath=Path('scratch-cache')/f'four-point-{M}-{mode}'
file=Path(str(basepath)+'-strong-candidate.npy');v=np.load(file if file.exists() else str(basepath)+'-warm-candidate.npy');nv=len(v);zz=np.r_[v,0.]
N=2187;F=np.array(list(product(range(3),repeat=7)),np.int8);powers=np.array([729,243,81,27,9,3,1],np.int64)
D=np.zeros((N,N),np.uint8)
for i in range(7):D+=F[:,i,None]!=F[None,:,i]
BALL1=[np.flatnonzero(D[x]==1) for x in range(N)]
BALL2=[np.flatnonzero(D[x]<=2) for x in range(N)]
B=74 if mode=='pub' else 70;CAP2=54 if mode=='pub' else 52
ell=M-B;u=min(38,M-2*ell);balanced=ell==u
mixed=[[1,1,1,3,9,18,38,111],[1,1,2,6,12,33,74],[1,2,4,9,22,54],[2,3,6,18,42],[2,6,12,28],[4,8,22],[8,16],[16]]
raw=np.fromfile('/tmp/a373-four-point-maps.bin',dtype=np.int32);vn,nr=raw[:2];p=2;assert vn==nv
heap=[];seen=set();counter=0;checks=[0,0];bad=[0,0];t0=time.monotonic()
def keep(r,viol,tag):
 global counter
 if viol<1e-7:return
 r=r.astype(np.int64);g=max(1,int(np.gcd.reduce(np.abs(r))));r//=g
 k=r.tobytes()
 if k in seen:return
 if len(heap)>=cap and viol<=heap[0][0]:return
 seen.add(k);counter+=1;item=(float(viol),counter,r,tag)
 if len(heap)<cap:heapq.heappush(heap,item)
 else:heapq.heapreplace(heap,item)
def vector(ids,w):
 return np.bincount(np.where(ids<0,nv,ids),weights=w,minlength=nv+1)[:nv].astype(np.int64)
def boxes(W):
 groups=defaultdict(list)
 for j in range(7):groups[tuple(W[:,j])].append(j)
 opts=[]
 for col,J in groups.items():
  missing=[z for z in range(3) if z not in set(col)]
  masks=[]
  for m in range(1,7):
   if len(missing)>=2 and [a for a in missing if m>>a&1]!=missing[:sum(m>>a&1 for a in missing)]:continue
   masks.append(m)
  opts.append((J,masks))
 for i in range(len(opts)):
  J,ms=opts[i]
  for m in ms:yield ((J[0],m),)
  for j in range(i,len(opts)):
   K,ns=opts[j]
   if i==j and len(J)<2:continue
   for m in ms:
    for n in ns:
     if i==j and n<m:continue
     yield ((J[0],m),(K[0] if i!=j else J[1],n))
# For small target swaps, pair/triple members each altered by exactly one coordinate.
for anum in range(nr):
 idx,k=map(int,raw[p:p+2]);p+=2;W=raw[p:p+7*k].reshape(k,7).astype(np.int8);p+=7*k
 V=raw[p:p+(1<<k)*(N+1)].reshape(1<<k,N+1);p+=(1<<k)*(N+1)
 if k<1:continue
 Twords=W@powers;Twords=Twords.astype(np.int32)
 G={}
 for t in range(1,1<<k):
  pts=Twords[[i for i in range(k) if t>>i&1]]
  G[t]=np.all(D[pts]>2,axis=0)
 boxlist=[]
 for bb in boxes(W):
  mask=np.full(7,7,np.int8)
  for i,j in bb:mask[i]=j
  J=np.all((mask[None,:]&(1<<F))!=0,axis=1);mm=sum(int(a).bit_count()==2 for a in mask);nn=sum(a==7 for a in mask)
  U=mixed[mm][nn]
  contained=sum((1<<i) for i,w in enumerate(Twords) if J[w])
  if contained:boxlist.append((J,U,contained))
 boxlist.append((np.ones(N,bool),111 if mode=='pub' else 105,(1<<k)-1))
 for selected in range(1<<k):
  comp=((1<<k)-1)^selected;I=[];sg=[];j=comp
  while True:
   I.append(selected|j);sg.append((-1)**j.bit_count())
   if not j:break
   j=(j-1)&comp
  I=np.array(I);sg=np.asarray(sg,np.int64)
  basis=vector(V[I,0],sg);bval=basis@v
  if bval<1e-10:continue
  MI=V[I,1:];Yv=(zz[np.where(MI<0,nv,MI)]*sg[:,None]).sum(axis=0)
  def row(Y):
   return vector(MI[:,Y].ravel(),np.repeat(sg,len(Y)))
  for J,U,contained in boxlist:
   t=contained
   while t:
    if t&comp: # target not entirely already selected
     Y=np.flatnonzero(J&G[t]);c=U-t.bit_count()
     checks[0]+=1;vi=float(Yv[Y].sum()-c*bval)
     if vi>1e-7:
      bad[0]+=1
      if len(heap)<cap or vi>heap[0][0]:keep(row(Y)-c*basis,vi,'replace')
    t=(t-1)&contained
  if not balanced or k not in (2,3) or selected!=(1<<k)-1:continue
  hist=np.zeros((7,3),np.int8)
  for i in range(7):hist[i]=np.bincount(W[:,i],minlength=3)
  for U in product(*(BALL1[int(x)] for x in Twords)):
   if any(D[U[i],U[j]]<3 for i in range(k) for j in range(i)):continue
   if all(np.array_equal(np.bincount(F[list(U),i],minlength=3),hist[i]) for i in range(7)):continue
   Y=np.unique(np.concatenate([BALL2[int(x)] for x in U]));Y=Y[~np.isin(Y,Twords)]
   checks[1]+=1;vi=float(bval-Yv[Y].sum())
   if vi>1e-7:
    bad[1]+=1
    if len(heap)<cap or vi>heap[0][0]:keep(basis-row(Y),vi,'swap')
 print('anchor',anum,'size',k,'checks',checks,'violated',bad,'kept',len(heap),'sec',round(time.monotonic()-t0,2),flush=True)
assert p==len(raw)
if heap:
 rows=sorted(heap,reverse=True);R=csr_matrix(np.array([q[2] for q in rows],np.int64));save_npz(str(basepath)+'-replacement-extra2.npz',R)
 print('RESULT',R.shape,'max',rows[0][0],'min',rows[-1][0], 'type counts',{z:sum(x[3]==z for x in rows) for z in ('swap','replace')},flush=True)
else:print('NO VIOLATED REPLACEMENT CUTS at candidate',flush=True)
