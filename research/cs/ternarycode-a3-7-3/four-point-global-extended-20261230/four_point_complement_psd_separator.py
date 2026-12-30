"""Translate universal integer root-PSD cuts, add exact Delsarte and B3 cuts,
and separate pair-conditioned selected/unselected PSD violations.
No bound until exact infeasibility certificate.
"""
import numpy as np,sys,json,time
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
from scipy.sparse.linalg import eigsh,ArpackNoConvergence
from itertools import product
from math import comb
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
file=Path(str(prefix)+'-strong-candidate.npy');v=np.load(file if file.exists() else str(prefix)+'-warm-candidate.npy');nv=len(v);N=2187
F=np.array(list(product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64)
M3=np.memmap(cache/'four-point-root3.bin',dtype=np.uint16,shape=(N,N),mode='r')
M3=np.where(M3==65535,nv,M3).astype(np.uint16)
D=np.zeros((N,N),np.uint8);A=D.copy();B=D.copy();C=D.copy();E=D.copy()
for i in range(7):
 x=F[:,i,None];y=F[None,:,i];D+=x!=y
 A+=(x!=0)&(y==0);B+=(x==0)&(y!=0);C+=(x!=0)&(x==y);E+=(x!=0)&(y!=0)&(x!=y)
lo=np.minimum(np.minimum(A,B),C);hi=np.maximum(np.maximum(A,B),C);mid=A+B+C-lo-hi
key=lo.astype(np.int32)+8*mid.astype(np.int32)+64*hi.astype(np.int32)+512*E.astype(np.int32)
keys,O=np.unique(key,return_inverse=True);O=O.reshape(N,N).astype(np.int16)
assert len(keys)==95
lt=np.full(95,65535,np.int64);ht=np.zeros(95,np.int64)
np.minimum.at(lt,O.ravel(),M3.ravel());np.maximum.at(ht,O.ravel(),M3.ravel());assert np.array_equal(lt,ht)
del A,B,C,E,key,lo,hi,mid,O
# Exact prior root PSD vectors universal under the same isometry action.
rows=[];rhs=[];seen=set()
def add(r,b=0):
 r=np.asarray(r,np.int64);g=max(1,int(np.gcd.reduce(np.abs(r))))
 if b%g==0:r=r//g;b=b//g
 k=(r.tobytes(),b)
 if k not in seen:seen.add(k);rows.append(r);rhs.append(b)
for n in ('105-scaled','111-scaled','111-allboxes','111-hall'):
 f=Path('/tmp')/f'a373-root-psd-{n}-cuts.json'
 if not f.exists():continue
 for item in json.load(open(f)):
  r=np.zeros(nv+1,np.int64);np.add.at(r,lt,np.array(item['coeff'],np.int64));add(r[:nv])
print('root PSD translated',len(rows),flush=True)
p=np.array([1,nv,nv,6,5,4,3,2],np.uint16);M2=p[D];vol=np.array([comb(7,d)*2**d for d in range(8)],np.int64)
for k in range(1,8):
 r=np.zeros(nv+1,np.int64)
 for d in range(8):
  kr=sum((-1)**j*2**(k-j)*comb(d,j)*comb(7-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=7-d)
  r[p[d]]-=vol[d]*kr
 add(r[:nv])
if M in (100,111):
 r=np.zeros(nv+1,np.int64)
 for d in range(1,8):
  if 7-d>=3:r[p[d]]-=M*vol[d]*comb(7-d,3)
 add(r[:nv],-2*(6090 if M==111 else 4836))
# selected/unselected pair PSD. For all words x,y, Mxy = m({x,y}), root
# map m({0,x,y}), pivot mapped via swapping 0 and 1 in its d coordinates.
# m({0,p,x,y}) is zero outside the valid anchor pair support.
vv=np.r_[v,0.]
t0=time.monotonic()
for d in range(1,8):
 G=F.copy();G[:,:d]=np.where(G[:,:d]<2,1-G[:,:d],G[:,:d]);perm=G@pw;R=M3[np.ix_(perm,perm)]
 H=np.full((N,N),nv,np.uint16)
 if d>=3:
  path=cache/f'four-point-pair-d{d}.bin';n,ai=np.fromfile(path,dtype=np.int32,count=2)
  names=np.fromfile(path,dtype=np.int32,count=int(n),offset=8)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r')
  H[np.ix_(names,names)]=np.where(mp==65535,nv,mp)
 patterns=[[(M2,1),(M3,-1),(R,-1),(H,1)]]
 if d>=3:patterns.append([(M3,1),(H,-1)])
 for typ,parts in enumerate(patterns):
  Q=sum(s*vv[J] for J,s in parts)
  try:ev,W=eigsh(Q,k=3,which='SA',tol=1e-6,maxiter=300)
  except ArpackNoConvergence as er:
   ev=er.eigenvalues;W=er.eigenvectors
   if not len(ev):print('pair',d,'typ',typ,'eigen UNKNOWN',flush=True);continue
  new=0
  for a,x in zip(ev,W.T):
   if a>=-1e-7:continue
   z=np.rint(x*10000).astype(np.int64);weights=(z[:,None]*z[None,:]).ravel()
   r=sum(-s*np.bincount(J.ravel(),weights=weights,minlength=nv+1)[:nv].astype(np.int64) for J,s in parts)
   exact=float(r@v);check=float(-z@Q@z)
   assert abs(exact-check)<=1e-4*max(1,abs(check))
   if exact>1e-7:add(r);new+=1
  print('pair',d,'type',typ,'min eig',float(ev.min()),'new',new,'sec',round(time.monotonic()-t0,2),flush=True)
  del Q
R=csr_matrix(np.array(rows,np.int64));save_npz(str(prefix)+'-extra-psd2-A.npz',R);np.save(str(prefix)+'-extra-psd2-b.npy',np.array(rhs,np.int64))
print('RESULT',R.shape,'violated',int(np.sum(R@v-np.array(rhs)>1e-7)),flush=True)
