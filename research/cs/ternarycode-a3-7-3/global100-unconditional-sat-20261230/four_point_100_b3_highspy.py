"""Warm-start row separation using the same HiGHS engine exposed by scipy.
Use generated cached exact integer matrices from four_point_global_lp.py.
"""
import numpy as np,sys,time
from pathlib import Path
from scipy.sparse import load_npz,save_npz,csr_matrix,vstack
from scipy.sparse.linalg import eigsh,ArpackNoConvergence
from highspy import Highs as _Highs,HighsLp,MatrixFormat,HighsModelStatus,HighsStatus
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');N=2187;assert M==100 and mode=='pub'
from fractions import Fraction
prefix=cache/f'four-point-{M}-{mode}'
A=load_npz(str(prefix)+'-A.npz');Q=load_npz(str(prefix)+'-Q.npz');rhs=np.load(str(prefix)+'-rhs.npz');b,q=rhs['b'],rhs['q']
nv=A.shape[1];assert nv==2249
base_n=A.shape[0]
obj=np.zeros(nv,np.int64);obj[6]=56000;obj[5]=28000;objscale=56000
# exact prior global proof R>=6, independent of newer reported bounds.
save_npz(str(prefix)+'-prior-r6.npz',csr_matrix(-obj[None,:]));np.save(str(prefix)+'-prior-r6-b.npy',np.array([-4836],np.int64))
active=np.zeros(base_n,bool)
for z in ('-warm-active.npy','-strong-active.npy','-b3-active.npy'):
 qpath=Path(str(prefix)+z)
 if qpath.exists():active|=np.load(qpath)[:base_n]
for z in ('-warm-candidate.npy','-strong-candidate.npy'):
 qpath=Path(str(prefix)+z)
 if qpath.exists():active|=(A@np.load(qpath)-b>1e-7)
active[:33762]=True;active[33762::97]=True
extra_seen=set()
def extract():
 mats=[];bounds=[]
 for suffix,bb in [('-replacement-extra.npz',None),('-replacement-extra2.npz',None),('-extra-psd-A.npz','-extra-psd-b.npy'),('-extra-psd2-A.npz','-extra-psd2-b.npy'),('-hole-products.npz',None),('-integer-cell-cuts.npz',None),('-b3-dynamic.npz','-b3-dynamic-b.npy'),('-selected-psd-resume.npz',None),('-fold-cuts.npz',None),('-histogram-cuts.npz',None),('-axis-histogram-cuts.npz',None),('-prior-r6.npz','-prior-r6-b.npy'),('-100-structure-cuts.npz',None),('-mixed-delsarte-cuts.npz',None),('-box-moment-cuts.npz',None),('-r-cost-cuts.npz',None),('-r-integer-hull-cuts.npz',None),('-conditional-R-cuts.npz',None),('-conditional-delsarte-cuts.npz',None),('-marked2-cuts.npz',None),('-marked3-cuts.npz',None)]:
  path=Path(str(prefix)+suffix)
  if not path.exists():continue
  ex=load_npz(path).tocsr();ex.sort_indices();rb=np.zeros(ex.shape[0],np.int64) if bb is None else np.load(str(prefix)+bb)
  take=[]
  for i in range(ex.shape[0]):
   z=slice(ex.indptr[i],ex.indptr[i+1]);key=(ex.indices[z].astype(np.int32).tobytes(),ex.data[z].astype(np.int64).tobytes(),int(rb[i]))
   if key not in extra_seen:extra_seen.add(key);take.append(i)
  if take:mats.append(ex[take]);bounds.append(rb[take])
 if mats:return vstack(mats,format='csr'),np.concatenate(bounds)
 return csr_matrix((0,nv),dtype=np.int64),np.zeros(0,np.int64)
if Path(str(prefix)+'-b3-psd-cuts.npy').exists():
 save_npz(str(prefix)+'-selected-psd-resume.npz',csr_matrix(np.load(str(prefix)+'-b3-psd-cuts.npy').reshape(-1,nv)))
ext,rb=extract();A=vstack([A,ext],format='csr');b=np.r_[b,rb];active=np.r_[active,np.ones(ext.shape[0],bool)]
# Keep raw exact matrices, scale numerical representation only.
Ascale=np.maximum(1,np.asarray(abs(A).max(axis=1).toarray()).ravel())
Qscale=np.maximum(1,np.asarray(abs(Q).max(axis=1).toarray()).ravel())
print('init base rows',int(active[:base_n].sum()),'unique exact extra rows',ext.shape[0],flush=True)
I=np.flatnonzero(active);R=vstack([Q.multiply((1./Qscale)[:,None]),A[I].multiply((1./Ascale[I])[:,None])],format='csr')
p=HighsLp();p.num_col_=nv;p.num_row_=R.shape[0]
p.col_cost_=obj.astype(float)/objscale;lo=np.zeros(nv);hi=np.ones(nv);lo[0]=hi[0]=N/M;lo[1]=hi[1]=1
p.col_lower_=lo;p.col_upper_=hi;p.row_lower_=np.r_[q/Qscale,np.full(len(I),-np.inf)];p.row_upper_=np.r_[q/Qscale,b[I]/Ascale[I]]
p.a_matrix_.format_=MatrixFormat.kRowwise;p.a_matrix_.num_col_=nv;p.a_matrix_.num_row_=R.shape[0];p.a_matrix_.start_=R.indptr;p.a_matrix_.index_=R.indices;p.a_matrix_.value_=R.data.astype(float)
h=_Highs()
for k,v in [('output_flag',True),('threads',1),('small_matrix_value',1e-12),('solver','ipm'),('run_crossover','off'),('primal_feasibility_tolerance',1e-7),('dual_feasibility_tolerance',1e-7),('time_limit',1800.0)]:
 assert h.setOptionValue(k,v)==HighsStatus.kOk
status=h.passModel(p);print('pass model status',status,flush=True);assert status!=HighsStatus.kError
del p,R
history=[Q,A[I]];histb=[q,b[I]];histscale=[Qscale,Ascale[I]]
bestLB=Fraction(0);best_saved=0
def certificate(sol):
 global bestLB,best_saved
 yd=np.array(sol.row_dual)
 sizes=np.concatenate(histscale)
 if len(yd)!=len(sizes) or not np.all(np.isfinite(yd)):return
 den=10**19
 yy=yd*objscale/sizes
 # Correct dual signs; exact residual correction makes any finite
 # multipliers valid, even if not numerically dual feasible.
 yy[len(q):]=np.minimum(0,yy[len(q):])
 Y=[int(round(float(z)*den)) for z in yy]
 R=[int(z)*den for z in obj];constant=0;offset=0
 for J,bb in zip(history,histb):
  for i in range(J.shape[0]):
   y=Y[offset+i]
   if y:
    constant+=y*int(bb[i])
    for col,a in zip(J.indices[J.indptr[i]:J.indptr[i+1]],J.data[J.indptr[i]:J.indptr[i+1]]):R[int(col)]-=y*int(a)
  offset+=J.shape[0]
 assert offset==len(Y) and all(z<=0 for z in Y[len(q):])
 numer=M*(constant+R[1]+sum(min(0,z) for z in R[2:]))+N*R[0]
 LB=Fraction(numer,M*den);ceil=-(-LB.numerator//LB.denominator)
 print('exact residual-corrected LB',float(LB),'integer lower',ceil,'nonzero multipliers',sum(bool(z) for z in Y),flush=True)
 if LB>bestLB:bestLB=LB
 if ceil>best_saved:
  best_saved=ceil
  Aall=vstack(history,format='csr');bb=np.concatenate(histb)
  save_npz(str(prefix)+'-b3-certificate-A.npz',Aall)
  np.save(str(prefix)+'-b3-certificate-b.npy',bb)
  import json
  json.dump(dict(den=den,multipliers=[[i,str(y)] for i,y in enumerate(Y) if y],eq=len(q),obj=obj.tolist(),residual=[str(z) for z in R],lower_num=str(LB.numerator),lower_den=str(LB.denominator),integer_lower=ceil),open(str(prefix)+'-b3-certificate.json','w'))
  print('saved exact certificate integer lower',ceil,flush=True)
pcuts=[];seen=set();dyn=[];dynb=[];t0=time.monotonic()
import subprocess,os
def add(A,b):
 A=csr_matrix(A);ss=np.maximum(1,np.asarray(abs(A).max(axis=1).toarray()).ravel());history.append(A.copy());histb.append(np.array(b,dtype=np.int64));histscale.append(ss);A=A.multiply((1./ss)[:,None]).tocsr();b=np.array(b,dtype=float)/ss
 assert h.addRows(A.shape[0],np.full(A.shape[0],-np.inf),np.array(b,dtype=float),A.nnz,A.indptr,A.indices,A.data.astype(float))==HighsStatus.kOk
round_count=0
for step in range(100):
 h.run();status=h.getModelStatus();print('step',step,'rows',h.getNumRow(),'ipm iters',h.getInfo().ipm_iteration_count,'status',status,'elapsed',round(time.monotonic()-t0,3),flush=True)
 sol=h.getSolution();info=h.getInfo()
 if status!=HighsModelStatus.kOptimal:
  print('NOT optimal',h.modelStatusToString(status),'value valid',sol.value_valid,'max primal infeas',info.max_primal_infeasibility,flush=True)
  if status==HighsModelStatus.kInfeasible:
   RR=vstack([A[np.flatnonzero(active)],*dyn,csr_matrix(np.array(pcuts).reshape(-1,nv))],format='csr')
   save_npz(str(prefix)+'-consolidated-infeasible-A.npz',RR);np.savez(str(prefix)+'-consolidated-infeasible-rhs.npz',b=np.r_[b[active],*dynb,np.zeros(len(pcuts))],q=q)
   break
  if not sol.value_valid or info.max_primal_infeasibility>1e-5:
   print('switch to simplex crossover fallback',flush=True)
   h.setOptionValue('solver','simplex');h.setOptionValue('run_crossover','on');h.run();status=h.getModelStatus();sol=h.getSolution()
   if status!=HighsModelStatus.kOptimal:print('fallback status',status,flush=True);break
 certificate(sol)
 v=np.array(sol.col_value)
 print('B3 numeric',float(obj@v),flush=True)
 if np.max(np.abs(Q@v-q)/Qscale)>1e-5:
  print('large equality residual; request crossover',flush=True)
  h.setOptionValue('run_crossover','on');h.run();sol=h.getSolution();status=h.getModelStatus();certificate(sol);v=np.array(sol.col_value)
  if np.max(np.abs(Q@v-q)/Qscale)>1e-5:print('still large equality residual, inconclusive',flush=True);break
 viol=(A@v-b)/Ascale;viol[active]=-np.inf
 k=np.flatnonzero(viol>1e-8)
 # Save current state for independent exact/heuristic separation.
 np.save(str(prefix)+'-strong-candidate.npy',v);np.save(str(prefix)+'-b3-active.npy',active[:base_n])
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
 if new:
  add(np.array(new),np.zeros(len(new)))
  print('selected-pair PSD cuts inserted',len(new),flush=True)
 # Separate complement PSD / combinatorial products / integrality once
 # the finite base LP is clear, deduplicate sparse integer rows.
 round_count+=1
 if round_count%2==1 or not new:
  for script in ('four_point_complement_psd_separator.py','four_point_hole_product_separator.py','four_point_integer_cell_separator.py','four_point_replacement_separator.py','four_point_fold_matching_separator.py'):
   print('separating',script,flush=True)
   r=subprocess.run([sys.executable,str(Path('source')/script),str(M),mode],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'},timeout=180)
   print('separator exit',r.returncode,r.stdout[-1200:],flush=True)
   if r.returncode:break
  x,xb=extract()
  print('new exact auxiliary cuts',x.shape[0],flush=True)
  if x.shape[0]:add(x,xb);dyn.append(x);dynb.append(xb);save_npz(str(prefix)+'-b3-dynamic.npz',vstack([ext,*dyn],format='csr'));np.save(str(prefix)+'-b3-dynamic-b.npy',np.r_[rb,*dynb])
  elif not new:
   print('No new separated cuts; numerical relaxation inconclusive, not code',flush=True);break
 np.save(str(prefix)+'-b3-psd-cuts.npy',np.asarray(pcuts,dtype=np.int64))
