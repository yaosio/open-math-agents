"""Condition integer-valued cell counts on an anchor membership event.
For integer L, E[(L-k)(L-k-1) 1_E]>=0 for every integer k.
For l<=L<=u, E[(L-l)(u-L) 1_E]>=0.
All emitted inequalities are homogeneous, exact integer coefficients.
"""
import numpy as np,sys,time
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
from itertools import product,combinations
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
path=Path(str(prefix)+'-strong-candidate.npy')
if not path.exists():path=Path(str(prefix)+'-warm-candidate.npy')
v=np.load(path);nv=len(v);N=2187;vv=np.r_[v,0.]
F=np.array(list(product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64)
D=np.zeros((N,N),np.uint8)
for i in range(7):D+=F[:,i,None]!=F[None,:,i]
M3=np.memmap(cache/'four-point-root3.bin',dtype=np.uint16,shape=(N,N),mode='r');M3=np.where(M3==65535,nv,M3).astype(np.uint16)
p=np.array([1,nv,nv,6,5,4,3,2],np.uint16);M2=p[D]
pairlo,pairhi=(4,17) if M==111 else (2,17) if M==105 and mode!='pub' else (0,18)
cells=[]
for j in (2,3):
 for axes in combinations(range(7),j):
  for col in product(range(3),repeat=j):
   X=np.flatnonzero(np.all(F[:,axes]==col,axis=1));l,u=(pairlo,pairhi) if j==2 else (0,9)
   cells.append((X,l,u))
rows=[];seen=set();t0=time.monotonic()
def count(J):return np.bincount(J.ravel(),minlength=nv+1)[:nv].astype(np.int64)
for d in range(1,8):
 G=F.copy();G[:,:d]=np.where(G[:,:d]<2,1-G[:,:d],G[:,:d]);perm=G@pw;R=M3[np.ix_(perm,perm)]
 H=np.full((N,N),nv,np.uint16);ai=nv
 if d>=3:
  path=cache/f'four-point-pair-d{d}.bin';n,ai=np.fromfile(path,dtype=np.int32,count=2);names=np.fromfile(path,dtype=np.int32,count=int(n),offset=8)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r');H[np.ix_(names,names)]=np.where(mp==65535,nv,mp)
 events=[([(M2,1),(M3,-1),(R,-1),(H,1)],[(0,1),(1,-2),(ai,1)]),([(M3,1),(H,-1)],[(1,1),(ai,-1)])]
 if d>=3:events.append(([(H,1)],[(ai,1)]))
 for typ,(parts,bc) in enumerate(events):
  er=np.zeros(nv+1,np.int64)
  for z,c in bc:er[z]+=c
  base=er@vv
  if base<1e-9:continue
  Q=sum(s*vv[J] for J,s in parts);diag=np.diag(Q);di=[np.diag(J) for J,s in parts];n0=len(rows);violations=0;maxviol=0.
  for X,l,u in cells:
   m1=float(diag[X].sum());m2=float(Q[np.ix_(X,X)].sum());k=int(np.floor(m1/base))
   r1=(2*k+1)*m1-m2-k*(k+1)*base;r2=m2-(l+u)*m1+l*u*base
   if max(r1,r2)<=1e-7:continue
   a=sum(s*count(I[X]) for (J,s),I in zip(parts,di));b=sum(s*count(J[np.ix_(X,X)]) for J,s in parts)
   for rr,r in [(r1,(2*k+1)*a-b-k*(k+1)*er[:nv]),(r2,b-(l+u)*a+l*u*er[:nv])]:
    if rr<=1e-7:continue
    assert abs(r@v-rr)<1e-7*max(1,abs(rr))
    g=max(1,int(np.gcd.reduce(np.abs(r))));r//=g
    if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
    violations+=1;maxviol=max(maxviol,rr)
  print('pair',d,'event',typ,'violations',violations,'unique added',len(rows)-n0,'max',maxviol,'sec',round(time.monotonic()-t0,2),flush=True)
  del Q
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-integer-cell-cuts.npz',R);print('RESULT',R.shape,flush=True)
# Global histogram moment separation has the same degree-four scope and
# produces homogeneous valid rows; include in the auxiliary integer cut file.
import subprocess
from scipy.sparse import load_npz,vstack
if Path('/tmp/a373-four-point-ambient.txt').exists() and Path('/tmp/a373-four-point-known99-moments.txt').exists():
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_histogram_moments.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-histogram-cuts.npz')
 R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined integer cell + global histogram cuts',R.shape,flush=True)
if Path('/tmp/a373-four-point-ambient-axes.txt').exists() and Path('/tmp/a373-four-point-known99-moments.txt').exists():
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_axis_histogram_moments.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-axis-histogram-cuts.npz');R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined cell + global + marked-axis histogram cuts',R.shape,flush=True)
if Path('/tmp/a373-four-point-ambient-axes.txt').exists() and Path('/tmp/a373-four-point-known99-moments.txt').exists():
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_box_moments.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-box-moment-cuts.npz');R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined all integer/histogram/mixed-box moment cuts',R.shape,flush=True)
if (cache/'four-point-mixed-delsarte-0-2.bin').exists():
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_mixed_delsarte_separator.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-mixed-delsarte-cuts.npz');R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined integer + mixed Delsarte slack product cuts',R.shape,flush=True)
if M==100:
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_100_structure_separator.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-100-structure-cuts.npz');R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined size100 global structural cuts',R.shape,flush=True)
if M==100:
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_r_cost_moments.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-r-cost-cuts.npz');R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined global R cost moment constraints',R.shape,flush=True)
 r=subprocess.run([sys.executable,str(Path('source')/'four_point_conditional_delsarte_separator.py'),str(M),mode],check=True)
 S=load_npz(str(prefix)+'-conditional-delsarte-cuts.npz');R=vstack([R,S],format='csr');save_npz(str(prefix)+'-integer-cell-cuts.npz',R)
 print('combined all conditional Delsarte constraints',R.shape,flush=True)
