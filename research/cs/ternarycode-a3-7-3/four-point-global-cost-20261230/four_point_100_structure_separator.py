"""Use independently reproduced Astra size-100 global theorems:
 each triple cell <=8, and n(i,a)>=36 implies every triple cell fixing
 (i,a) nonempty. Since n(i,a)<=38, n(i,a)-3t(T,y)<=35.
These hold unconditionally, using published small code classifications.
"""
import numpy as np,sys,time
from itertools import combinations,product
from scipy.sparse import csr_matrix,save_npz
from pathlib import Path
M=int(sys.argv[1]);mode=sys.argv[2];assert M==100
cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);N=2187;vv=np.r_[v,0.]
F=np.array(list(product(range(3),repeat=7)),np.int8)
S=[np.flatnonzero(F[:,i]==a) for i in range(7) for a in range(3)]
Ts=[];sections=[]
for I in combinations(range(7),3):
 for z in product(range(3),repeat=3):
  Ts.append(np.flatnonzero(np.all(F[:,I]==z,axis=1)));sections.append([3*j+a for j,a in zip(I,z)])
T=np.array(Ts);S=np.array(S);sections=np.array(sections)
raw=np.fromfile('/tmp/a373-four-point-maps.bin',dtype=np.int32);vn,nr=raw[:2];p=2;assert vn==nv
rows=[];seen=set();checks=0;bad=0;t0=time.monotonic()
def vec(ids,w):
 return np.bincount(np.where(ids<0,nv,ids),weights=w,minlength=nv+1)[:nv].astype(np.int64)
for _ in range(nr):
 idx,k=map(int,raw[p:p+2]);p+=2;W=raw[p:p+7*k].reshape(k,7).astype(np.int8);p+=7*k;V=raw[p:p+(1<<k)*(N+1)].reshape(1<<k,N+1);p+=(1<<k)*(N+1)
 for selected in range(1<<k):
  comp=((1<<k)-1)^selected;I=[];sg=[];j=comp
  while True:
   I.append(selected|j);sg.append((-1)**j.bit_count())
   if not j:break
   j=(j-1)&comp
  I=np.array(I);sg=np.asarray(sg,np.int64);base=vec(V[I,0],sg);bval=base@v
  if bval<1e-10:continue
  MI=V[I,1:];Yv=(vv[np.where(MI<0,nv,MI)]*sg[:,None]).sum(axis=0)
  tv=Yv[T].sum(axis=1);sv=Yv[S].sum(axis=1)
  violations=tv-8*bval;rowsv=sv[sections]-3*tv[:,None]-35*bval
  def rr(X):return vec(MI[:,X].ravel(),np.repeat(sg,len(X)))
  def keep(row):
   global bad
   bad+=1
   g=max(1,int(np.gcd.reduce(np.abs(row))));row//=g
   if row.tobytes() not in seen:seen.add(row.tobytes());rows.append(row)
  checks+=len(tv)*4
  ids=np.flatnonzero(violations>1e-7)
  for t in ids[np.argsort(-violations[ids])[:100]]:keep(rr(T[t])-8*base)
  ids=np.flatnonzero(rowsv.ravel()>1e-7)
  for key in ids[np.argsort(-rowsv.ravel()[ids])[:100]]:
   t,j=divmod(int(key),3);keep(rr(S[sections[t,j]])-3*rr(T[t])-35*base)
print('RESULT checks',checks,'violations',bad,'unique',len(rows),'seconds',time.monotonic()-t0,flush=True)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-100-structure-cuts.npz',R)
