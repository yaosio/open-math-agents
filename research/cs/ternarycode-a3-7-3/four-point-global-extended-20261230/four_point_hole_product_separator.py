"""Exact linearization of products of valid packing slacks conditioned on
membership of an anchor pair. Can use arbitrary integer-vector moments.
Only rows violated by the numeric candidate are emitted.
"""
import numpy as np,sys,time
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
from itertools import product
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
path=Path(str(prefix)+'-strong-candidate.npy')
if not path.exists():path=Path(str(prefix)+'-warm-candidate.npy')
v=np.load(path);nv=len(v);N=2187;vv=np.r_[v,0.]
F=np.array(list(product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64)
D=np.zeros((N,N),np.uint8)
for i in range(7):D+=F[:,i,None]!=F[None,:,i]
M3=np.memmap(cache/'four-point-root3.bin',dtype=np.uint16,shape=(N,N),mode='r');M3=np.where(M3==65535,nv,M3).astype(np.uint16)
p=np.array([1,nv,nv,6,5,4,3,2],np.uint16);M2=p[D]
# Slacks f_a = h_a - ∑ c_ax X_x. All f>=0.
# Ball-hole h=1,c=radius1. At balanced max endpoint use
# blocker slack h=-2,c=negative radius2 plus extra center.
B1=csr_matrix(D<=1,dtype=np.int8);B2=csr_matrix(-(D<=2).astype(np.int8));B2.setdiag(-2)
Nmax=111 if mode=='pub' else 105
endpoint=M==Nmax
families=[('hole',B1,1)]
if endpoint:families.append(('block',B2,-2))
rows=[];seen=set();t0=time.monotonic()
def vvrow(J,w):return np.bincount(J.ravel(),weights=w.ravel(),minlength=nv+1)[:nv].astype(np.int64)
for d in range(1,8):
 G=F.copy();G[:,:d]=np.where(G[:,:d]<2,1-G[:,:d],G[:,:d]);perm=G@pw;R=M3[np.ix_(perm,perm)]
 pivot=int(np.array([1]*d+[0]*(7-d))@pw)
 H=np.full((N,N),nv,np.uint16);ai=nv
 if d>=3:
  path=cache/f'four-point-pair-d{d}.bin';n,ai=np.fromfile(path,dtype=np.int32,count=2);names=np.fromfile(path,dtype=np.int32,count=int(n),offset=8)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r');H[np.ix_(names,names)]=np.where(mp==65535,nv,mp)
 events=[
  ([(M2,1),(M3,-1),(R,-1),(H,1)],[(0,1),(1,-2),(ai,1)]),
  ([(M3,1),(H,-1)],[(1,1),(ai,-1)]),
 ]
 if d>=3:events.append(([(H,1)],[(ai,1)]))
 for typ,(parts,bc) in enumerate(events):
  er=np.zeros(nv+1,np.int64)
  for z,c in bc:er[z]+=c
  base=er@vv
  if base<1e-9:continue
  Q=sum(s*vv[J] for J,s in parts)
  diag=np.diag(Q);di=[np.diag(J) for J,s in parts]
  for ia,(na,L,a) in enumerate(families):
   QL=L@Q;u=L@diag
   for ib in range(ia,len(families)):
    nb,K,b=families[ib];w=K@diag
    # ∑ (a-LX)(b-KX)*event.
    Z=QL@K.T;Z+=a*b*base;Z-=b*u[:,None];Z-=a*w[None,:]
    ids=np.flatnonzero(Z.ravel()<-1e-7)
    if not len(ids):continue
    _,ii=np.unique(np.round(Z.ravel()[ids],10),return_index=True);best=ids[ii[:150]]
    added=0
    for num in best:
     i,j=divmod(int(num),N)
     l=L.indices[L.indptr[i]:L.indptr[i+1]];lc=L.data[L.indptr[i]:L.indptr[i+1]].astype(np.int64)
     k=K.indices[K.indptr[j]:K.indptr[j+1]];kc=K.data[K.indptr[j]:K.indptr[j+1]].astype(np.int64)
     r=-a*b*er[:nv].copy()
     for (J,s),I in zip(parts,di):
      r+=s*(b*vvrow(I[l],lc)+a*vvrow(I[k],kc)-vvrow(J[np.ix_(l,k)],lc[:,None]*kc[None,:]))
     assert abs(float(r@v)+Z[i,j])<1e-6*max(1,abs(Z[i,j]))
     g=max(1,int(np.gcd.reduce(np.abs(r))));r//=g
     if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r);added+=1
    print('pair',d,'event',typ,na,nb,'violations',len(ids),'min',float(Z.ravel()[best[0]]),'added',added,'sec',round(time.monotonic()-t0,2),flush=True)
    del Z
   del QL
  del Q
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-hole-products.npz',R);print('RESULT',R.shape,flush=True)
