"""Condition exact global R>=6 and projection/axis cost constraints on
membership of any two anchors. This uses degree four, all actual size100
codes, and the independent Astra crossing theorem, not a case split.
"""
import numpy as np,sys,time
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
from itertools import product,combinations
M=int(sys.argv[1]);mode=sys.argv[2];assert M==100
cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}';v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);N=2187;vv=np.r_[v,0.]
F=np.array(list(product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64)
D=np.zeros((N,N),np.uint8)
for i in range(7):D+=F[:,i,None]!=F[None,:,i]
M3=np.memmap(cache/'four-point-root3.bin',dtype=np.uint16,shape=(N,N),mode='r');M3=np.where(M3==65535,nv,M3).astype(np.uint16)
p=np.array([1,nv,nv,6,5,4,3,2],np.uint16);M2=p[D]
TT=list(combinations(range(7),3));Ts=[]
for I in TT:
 z=F[:,I]@np.array([9,3,1]);Ts.append(np.array([np.flatnonzero(z==a) for a in range(27)],np.int32))
rows=[];seen=set();checks=0;t0=time.monotonic()
def add(r,force=False):
 q=float(r@v)
 if q<=1e-7 and not force:return
 g=max(1,int(np.gcd.reduce(np.abs(r))));r=r//g
 if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
for d in range(1,8):
 G=F.copy();G[:,:d]=np.where(G[:,:d]<2,1-G[:,:d],G[:,:d]);perm=G@pw;other=M3[np.ix_(perm,perm)]
 H=np.full((N,N),nv,np.uint16);ai=nv
 if d>=3:
  path=cache/f'four-point-pair-d{d}.bin';n,ai=np.fromfile(path,dtype=np.int32,count=2);names=np.fromfile(path,dtype=np.int32,count=int(n),offset=8)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r');H[np.ix_(names,names)]=np.where(mp==65535,nv,mp)
 events=[([(M2,1),(M3,-1),(other,-1),(H,1)],[(0,1),(1,-2),(ai,1)]),([(M3,1),(H,-1)],[(1,1),(ai,-1)])]
 if d>=3:events.append(([(H,1)],[(ai,1)]))
 for typ,(parts,bc) in enumerate(events):
  er=np.zeros(nv+1,np.int64)
  for z,c in bc:er[z]+=c
  base=er@vv
  if base<1e-10:continue
  Q=sum(s*vv[J] for J,s in parts)
  # Exact coefficient rows via every projection's 27 cells.
  proj=[]
  for X in Ts:
   rr=-376*er[:nv].copy()
   for J,s in parts:
    z=J[X[:,:,None],X[:,None,:]].ravel()
    rr+=s*np.bincount(z,minlength=nv+1)[:nv].astype(np.int64)
   proj.append(rr)
  P=np.array(proj);RR=P.sum(axis=0);r0=RR@v
  add(12*er[:nv]-RR,True) # 2R>=12 on every conditioning event.
  add(RR-14280*er[:nv])
  # q crossing: all but at most one axis has a positive projection cost.
  A=np.array([P[[j for j,I in enumerate(TT) if i in I]].sum(axis=0) for i in range(7)])
  old=len(rows)
  for x in P:
   add(-x);add(x-RR+2*er[:nv]) # every projection R_T<=R-1
  for i,x in enumerate(A):
   add(-x);add(x-RR)
   for y in A[:i]:add(2*er[:nv]-x-y)
  checks+=2+70+14+21
  print('pair',d,'event',typ,'cond R2',float(r0/base),'new rows',len(rows)-old,'all cuts',len(rows),'sec',round(time.monotonic()-t0,2),flush=True)
  del Q
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-conditional-R-cuts.npz',R)
print('RESULT',R.shape,'violated',int(np.sum(R@v>1e-7)),'checks',checks,flush=True)
