"""Warm-start row separation using the same HiGHS engine exposed by scipy.
Use generated cached exact integer matrices from four_point_global_lp.py.
"""
import numpy as np,sys,time
from pathlib import Path
from scipy.sparse import load_npz,save_npz,csr_matrix,vstack
from scipy.sparse.linalg import eigsh,ArpackNoConvergence
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat,HighsModelStatus,HighsStatus
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');N=2187
prefix=cache/f'four-point-{M}-{mode}'
A=load_npz(str(prefix)+'-A.npz');Q=load_npz(str(prefix)+'-Q.npz');rhs=np.load(str(prefix)+'-rhs.npz');b,q=rhs['b'],rhs['q']
nv=A.shape[1];assert nv==2249
base_n=A.shape[0]
active=np.load(str(prefix)+'-warm-active.npy') if Path(str(prefix)+'-warm-active.npy').exists() else np.zeros(base_n,bool)
assert len(active)==base_n
active[:33762]=True;active[33762::97]=True
extras=[];rhs_extra=[]
for suffix,bb in [('-replacement-extra.npz',None),('-extra-psd-A.npz','-extra-psd-b.npy')]:
 path=Path(str(prefix)+suffix)
 if path.exists():
  ex=load_npz(path);extras.append(ex);rhs_extra.append(np.zeros(ex.shape[0],np.int64) if bb is None else np.load(str(prefix)+bb))
if extras:
 A=vstack([A,*extras],format='csr');b=np.r_[b,*rhs_extra];active=np.r_[active,np.ones(A.shape[0]-base_n,bool)]
print('initial rows',int(active.sum()),'extra rows',A.shape[0]-base_n,flush=True)
I=np.flatnonzero(active);R=vstack([Q,A[I]],format='csr')
p=HighsLp();p.num_col_=nv;p.num_row_=R.shape[0]
p.col_cost_=np.zeros(nv);lo=np.zeros(nv);hi=np.ones(nv);lo[0]=hi[0]=N/M;lo[1]=hi[1]=1
p.col_lower_=lo;p.col_upper_=hi;p.row_lower_=np.r_[q,np.full(len(I),-np.inf)];p.row_upper_=np.r_[q,b[I]]
p.a_matrix_.format_=MatrixFormat.kRowwise;p.a_matrix_.num_col_=nv;p.a_matrix_.num_row_=R.shape[0];p.a_matrix_.start_=R.indptr;p.a_matrix_.index_=R.indices;p.a_matrix_.value_=R.data.astype(float)
h=_Highs()
for k,v in [('output_flag',False),('threads',1),('solver','ipm'),('run_crossover','off'),('primal_feasibility_tolerance',1e-8),('dual_feasibility_tolerance',1e-8),('time_limit',1800.0)]:
 assert h.setOptionValue(k,v)==HighsStatus.kOk
assert h.passModel(p)==HighsStatus.kOk
del p,R
pcuts=[];seen=set();t0=time.monotonic()
def add(A,b):
 A=csr_matrix(A)
 assert h.addRows(A.shape[0],np.full(A.shape[0],-np.inf),np.array(b,dtype=float),A.nnz,A.indptr,A.indices,A.data.astype(float))==HighsStatus.kOk
for step in range(200):
 h.run();status=h.getModelStatus();print('step',step,'rows',h.getNumRow(),'ipm iters',h.getInfo().ipm_iteration_count,'status',status,'elapsed',round(time.monotonic()-t0,3),flush=True)
 if status!=HighsModelStatus.kOptimal:
  print('NOT optimal',h.modelStatusToString(status),flush=True)
  if status==HighsModelStatus.kInfeasible:
   RR=vstack([A[np.flatnonzero(active)],csr_matrix(np.array(pcuts).reshape(-1,nv))],format='csr')
   save_npz(str(prefix)+'-strong-infeasible-A.npz',RR);np.savez(str(prefix)+'-strong-infeasible-rhs.npz',b=np.r_[b[active],np.zeros(len(pcuts))],q=q)
  break
 v=np.array(h.getSolution().col_value)
 assert np.max(np.abs(Q@v-q))<=1e-6
 viol=A@v-b;viol[active]=-np.inf
 k=np.flatnonzero(viol>1e-7)
 # Save current state for independent exact/heuristic separation.
 np.save(str(prefix)+'-strong-candidate.npy',v);np.save(str(prefix)+'-strong-active.npy',active)
 if len(k):
  best=k[np.argsort(-viol[k])[:6000]];active[best]=True
  add(A[best],b[best]);print('linear violated',len(k),'max',viol[best[0]],'added',len(best),flush=True);continue
 new=[];mins=[]
 for d in range(3,8):
  path=cache/f'four-point-pair-d{d}.bin';n,idx=np.fromfile(path,dtype=np.int32,count=2)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r')
  ix=np.where(mp==65535,nv,mp).astype(np.uint16);B=np.r_[v,0.0][ix]
  try:ev,W=eigsh(B,k=5,which='SA',tol=1e-6,maxiter=500)
  except ArpackNoConvergence as er:
   ev=er.eigenvalues;W=er.eigenvectors
   if not len(ev):mins.append(None);continue
  mins.append(float(ev.min()))
  for a,x in zip(ev,W.T):
   if a>=-1e-7:continue
   z=np.rint(x*10000).astype(np.int64)
   r=-np.bincount(ix.ravel(),weights=(z[:,None]*z[None,:]).ravel(),minlength=nv+1)[:nv].astype(np.int64);g=max(1,int(np.gcd.reduce(np.abs(r))));r//=g
   if r@v>1e-7 and r.tobytes() not in seen:seen.add(r.tobytes());new.append(r);pcuts.append(r)
  del B,ix,mp
 print('ALL LINEAR ROWS SAT; pair PSD min eigen',mins,'new cuts',len(new),flush=True)
 if not new:
  print('NO NEW CUTS, not a certificate or actual code',flush=True);break
 add(np.array(new),np.zeros(len(new)))
 np.save(str(prefix)+'-strong-psd-cuts.npy',np.asarray(pcuts,dtype=np.int64))
