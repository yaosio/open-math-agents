"""Vectorized exact periodic residue upper envelope, certifiable from finite pair inequalities."""
import numpy as np,sys,time,json
from pathlib import Path
from residues import maxres
from frontier import upper
m=int(sys.argv[1]);Bs=list(map(int,sys.argv[2:]));p=Path('intcomplexity');K=117;E=upper(K);T=time.perf_counter();fn=p/f'res-{m}-{K}.npy'
if fn.exists():A=np.load(fn)
else:A=maxres(K,m);np.save(fn,A)
print('exact residue table',m,'seconds',time.perf_counter()-T,flush=True)
r=np.arange(m,dtype=np.int64);S=((r[:,None]+r)%m).ravel();P=((r[:,None]*r)%m).ravel()
for B in Bs:
 assert 2*B+4<=K;C=np.zeros((3,m),dtype=np.int64);T=time.perf_counter()
 for j in range(3):
  for k in range(B+j,K+1,3):
   d=3**((k-B)//3);C[j]=np.maximum(C[j],(A[k]+d-1)//d)
 def U(k):
  if k<B:return A[k]
  q,j=divmod(k-B,3);return 3**q*C[j]
 for step in range(100):
  changed=0
  for a in range(1,B+3):
   for b in range(a,B+3):
    k=a+b
    if k<B:continue
    q,j=divmod(k-B,3);d=3**q;v=U(a);w=U(b);nz=(v[:,None]>0)&(w>0);Z=np.zeros(m,dtype=np.int64)
    np.maximum.at(Z,S,np.where(nz,v[:,None]+w,0).ravel());np.maximum.at(Z,P,(v[:,None]*w).ravel())
    Z=(Z+d-1)//d;Z=np.minimum(Z,E[B+j]);nv=np.maximum(C[j],Z);changed+=int((nv>C[j]).sum());C[j]=nv
  if not changed:break
 else:raise RuntimeError('no convergence')
 # Independent vector verification of the actual finite closure, no clipping.
 for a in range(1,B+3):
  for b in range(a,B+3):
   v,w=U(a),U(b);W=U(a+b);nz=(v[:,None]>0)&(w>0);assert np.all(np.where(nz,v[:,None]+w,0).ravel()<=W[S]);assert np.all((v[:,None]*w).ravel()<=W[P]);
 print('periodic',m,B,'passes',step+1,'cells',(B+3)*m,'seconds',time.perf_counter()-T,flush=True)
 json.dump({'m':m,'B':B,'small':A[:B].tolist(),'C':C.tolist()},open(p/f'periodic-{m}-{B}.json','w'))
