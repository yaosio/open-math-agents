"""Conditional Delsarte on arbitrary mixed subboxes, using degree-four
pair-conditional moments. All selected/unselected anchor events are valid
conditioning factors. Separate only violated exact integer constraints.
"""
import numpy as np,sys,time
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
from itertools import product,combinations
from math import comb
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);N=2187;vv=np.r_[v,0.]
F=np.array(list(product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64)
D=np.zeros((N,N),np.uint8)
for i in range(7):D+=F[:,i,None]!=F[None,:,i]
M3=np.memmap(cache/'four-point-root3.bin',dtype=np.uint16,shape=(N,N),mode='r');M3=np.where(M3==65535,nv,M3).astype(np.uint16)
p=np.array([1,nv,nv,6,5,4,3,2],np.uint16);M2=p[D]
def kr(n,q,k,d):return sum((-1)**j*(q-1)**(k-j)*comb(d,j)*comb(n-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=n-d)
tables={}
for r,b in [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)]:
 t=7-r-b
 tab=np.array([[kr(b,2,j,x)*kr(t,3,k,y) for x in range(b+1) for y in range(t+1)] for j in range(b+1) for k in range(t+1)],np.int64)
 tables[r,b]=tab
rows=[];seen=set();checks=0;t0=time.monotonic()
for d in range(1,8):
 G=F.copy();G[:,:d]=np.where(G[:,:d]<2,1-G[:,:d],G[:,:d]);perm=G@pw;R=M3[np.ix_(perm,perm)]
 H=np.full((N,N),nv,np.uint16);ai=nv
 if d>=3:
  path=cache/f'four-point-pair-d{d}.bin';n,ai=np.fromfile(path,dtype=np.int32,count=2);names=np.fromfile(path,dtype=np.int32,count=int(n),offset=8)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r');H[np.ix_(names,names)]=np.where(mp==65535,nv,mp)
 events=[([(M2,1),(M3,-1),(R,-1),(H,1)],[(0,1),(1,-2),(ai,1)]),([(M3,1),(H,-1)],[(1,1),(ai,-1)])]
 if d>=3:events.append(([(H,1)],[(ai,1)]))
 # Axes of the same fixed-anchor column type can permute. In equal
 # columns 1 and2 interchangeable; in different columns all symbols fixed.
 groups=[(list(range(d)),list(range(1,7))), (list(range(d,7)),[1,2,3,6])]
 specs=[()]
 for i,(I,ms) in enumerate(groups):
  if not I:continue
  for a in ms:specs.append(((I[0],a),))
  for j in range(i,2):
   J,ns=groups[j]
   if not J or (i==j and len(I)<2):continue
   for a in ms:
    for b in ns:
     if i==j and b<a:continue
     specs.append(((I[0],a),(I[1] if i==j else J[0],b)))
 for typ,(parts,bc) in enumerate(events):
  er=np.zeros(nv+1,np.int64)
  for z,c in bc:er[z]+=c
  base=er@vv
  if base<1e-10:continue
  Q=sum(s*vv[J] for J,s in parts)
  old=len(rows);viol=0;mx=0.
  for spec in specs:
   mask=np.full(7,7,np.int8)
   for i,a in spec:mask[i]=a
   Y=np.flatnonzero(np.all((mask[None,:]&(1<<F))!=0,axis=1))
   bits=[i for i,a in spec if int(a).bit_count()==2];b=len(bits);r=len(spec)-b;t=7-r-b
   if b==0:db=np.zeros((len(Y),len(Y)),np.uint8)
   else:
    db=np.zeros((len(Y),len(Y)),np.uint8)
    for j in bits:db+=F[Y,j,None]!=F[Y,j][None,:]
   dt=D[np.ix_(Y,Y)]-db
   idx=db.astype(np.int32)*(t+1)+dt
   hist=np.bincount(idx.ravel(),weights=Q[np.ix_(Y,Y)].ravel(),minlength=(b+1)*(t+1))
   tab=tables[r,b];val=tab@hist;checks+=len(val)
   bad=np.flatnonzero(val<-1e-7)
   for j in bad:
    weights=tab[j,idx].ravel()
    rr=-sum(s*np.bincount(J[np.ix_(Y,Y)].ravel(),weights=weights,minlength=nv+1)[:nv].astype(np.int64) for J,s in parts)
    assert abs(rr@v+val[j])<1e-6*max(1,-val[j])
    g=max(1,int(np.gcd.reduce(np.abs(rr))));rr//=g
    if rr.tobytes() not in seen:seen.add(rr.tobytes());rows.append(rr)
    viol+=1;mx=max(mx,-val[j])
  print('pair',d,'event',typ,'viols',viol,'new',len(rows)-old,'max',mx,'sec',round(time.monotonic()-t0,2),flush=True)
  del Q
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-conditional-delsarte-cuts.npz',R);print('RESULT',R.shape,'tests',checks,flush=True)
