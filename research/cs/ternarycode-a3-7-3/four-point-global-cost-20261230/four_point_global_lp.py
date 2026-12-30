"""Fourth-order isometry orbit moment LP. All constraints valid for real codes.
Numeric LP infeasibility is only a candidate until independently rational-certified.
"""
import numpy as np,sys,time,itertools,struct
from collections import defaultdict
from array import array
import gc
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from math import comb
from itertools import combinations,combinations_with_replacement as cwr,product
SIZE=int(sys.argv[1]);mode=sys.argv[2] if len(sys.argv)>2 else 'pub'
assert SIZE in (100,105,111)
N=2187
B=74 if mode=='pub' else 70
CAP2=54 if mode=='pub' else 52
lo=SIZE-B;hi=min(38,SIZE-2*lo)
balanced=(lo==hi)
F=np.array(list(product(range(3),repeat=7)),np.int8)
D=np.zeros((N,N),np.int8)
for i in range(7):D+=F[:,i,None]!=F[None,:,i]
s=F@np.array([729,243,81,27,9,3,1],np.int64)
assert np.array_equal(s,np.arange(N))
BALL1=[np.flatnonzero(D[x]<=1) for x in range(N)]
BALL2=[np.flatnonzero(D[x]<=2) for x in range(N)]
raw=np.fromfile('/tmp/a373-four-point-maps.bin',dtype=np.int32);nv,nr=raw[:2];p=2
anchors=[]
for _ in range(nr):
 idx,k=map(int,raw[p:p+2]);p+=2
 W=raw[p:p+7*k].reshape(k,7).astype(np.int8);p+=7*k
 v=raw[p:p+(1<<k)*(N+1)].reshape(1<<k,N+1);p+=(1<<k)*(N+1)
 anchors.append((idx,k,W,v[:,0],v[:,1:]))
assert p==len(raw)
print('nv',nv,'anchor orbits',nr,'size',SIZE,'bounds',lo,hi,flush=True)
# Use index nv as a dummy for forbidden events. Vectorized bin count.
def vec(I,w=None):
 I=np.asarray(I);I=np.where(I<0,nv,I)
 return np.bincount(I,weights=w,minlength=nv+1)[:nv].astype(np.int64)
class Rows:
 def __init__(self):self.ptr=array('i',[0]);self.c=array('i');self.v=array('i');self.b=[];self.seen=set()
 def add(self,r,b=0):
  q=np.flatnonzero(r);v=r[q]
  if not len(q):
   assert b>=0
   return
  # Rows are integer; normalize common divisor and deduplicate.
  g=max(1,int(np.gcd.reduce(np.abs(v))))
  if b==0 or b%g==0:v=v//g;b=b//g
  key=(q.astype(np.int16).tobytes(),v.astype(np.int32).tobytes(),b)
  if key in self.seen:return
  self.seen.add(key);self.c.extend(q.tolist());self.v.extend(v.tolist());self.ptr.append(len(self.c));self.b.append(int(b))
 def sparse(self):
  return csr_matrix((np.frombuffer(self.v,dtype=np.int32),np.frombuffer(self.c,dtype=np.int32),np.frombuffer(self.ptr,dtype=np.int32)),shape=(len(self.b),nv))
U=Rows();E=Rows()
# Atomic membership probabilities in every unordered <=4-point orbit, including forbidden tuples.
for line in open('/tmp/a373-four-point-atomic.txt'):
 a=list(map(int,line.split()[1:]));k=a[0];ids=np.array(a[1:]);assert len(ids)==1<<k
 for selected in range(1<<k):
  comp=((1<<k)-1)^selected
  subs=[];weights=[]
  j=comp
  while True:
   subs.append(ids[selected|j]);weights.append((-1)**j.bit_count())
   if not j:break
   j=(j-1)&comp
  U.add(-vec(subs,weights))
atomic=len(U.b);print('atomic rows',atomic,flush=True)
mixed=[
 [1,1,1,3,9,18,38,111],
 [1,1,2,6,12,33,B],
 [1,2,4,9,22,CAP2],
 [2,3,6,18,42],
 [2,6,12,28],
 [4,8,22],
 [8,16],
 [16]]
def orbit_points(W):
 # exact representative under coordinate permutations of equal anchor columns,
 # and permutations of unoccupied symbols at each coordinate.
 groups=defaultdict(list)
 for j in range(7):groups[tuple(W[:,j])].append(j)
 opts=[]
 for col,J in groups.items():
  avail=sorted(set(col));missing=[z for z in range(3) if z not in avail]
  if missing:avail.append(missing[0])
  opts.append((J,list(cwr(sorted(avail),len(J)))))
 for vals in product(*(o[1] for o in opts)):
  a=np.zeros(7,np.int64)
  for (J,_),q in zip(opts,vals):a[J]=q
  yield int(a@np.array([729,243,81,27,9,3,1]))
def orbit_boxes(W):
 # All mixed subboxes restricting at most two coordinates, exact orbit reps.
 groups=defaultdict(list)
 for j in range(7):groups[tuple(W[:,j])].append(j)
 opts=[]
 for col,J in groups.items():
  missing=[z for z in range(3) if z not in set(col)]
  masks=[]
  for m in range(1,7):
   if len(missing)>=2:
    # among missing symbols, use the first k only.
    z=[a for a in missing if m>>a&1]
    if z!=missing[:len(z)]:continue
   masks.append(m)
  opts.append((J,masks))
 seen=set()
 for i in range(len(opts)):
  J,ms=opts[i]
  for m in ms:yield (((J[0],m),),)
  for q in range(i,len(opts)):
   K,ns=opts[q]
   if i==q and len(J)<2:continue
   for m in ms:
    for n in ns:
     if i==q and n<m:continue
     yield (((J[0],m),(K[0] if i!=q else J[1],n)),)
t0=time.monotonic()
for anum,(idx,k,W,ids,mp) in enumerate(anchors):
 # all conditional memberships (not just all-selected).
 centers=list(orbit_points(W))
 boxes=[]
 for (z,) in orbit_boxes(W):
  m=np.full(7,7,np.int8)
  for i,a in z:m[i]=a
  Y=np.flatnonzero(np.all((m[None,:]&(1<<F))!=0,axis=1))
  mm=sum(int(a).bit_count()==2 for a in m);nn=sum(a==7 for a in m)
  cap=mixed[mm][nn];assert len(Y)==2**mm*3**nn
  boxes.append((Y,cap))
 # Also include all 3-coordinate fixed sections and full three-binary boxes in rooted first-order case; rich mixed caps already at two coordinates.
 for selected in range(1<<k):
  comp=((1<<k)-1)^selected
  I=[];sg=[];j=comp
  while True:
   I.append(selected|j);sg.append((-1)**j.bit_count())
   if not j:break
   j=(j-1)&comp
  I=np.array(I);sg=np.array(sg,dtype=np.int64)
  base=vec(ids[I],sg)
  if not np.any(base):continue
  M=mp[I]
  def Yvec(Y,w=None):
   pp=M[:,Y]
   if w is None:return vec(pp.ravel(),np.repeat(sg,len(Y)))
   return vec(pp.ravel(),(sg[:,None]*w[None,:]).ravel())
  if selected==(1<<k)-1:
   E.add(Yvec(np.arange(N))-SIZE*base)
  # all coordinate color mass bounds, equal at the endpoint
  for i in range(7):
   for a in range(3):
    r=Yvec(np.flatnonzero(F[:,i]==a))
    if balanced:E.add(r-lo*base)
    else:U.add(r-hi*base);U.add(lo*base-r)
  for Y,cap in boxes:U.add(Yvec(Y)-cap*base)
  # All radius-one balls, and global max-bound replacement coverage at endpoint.
  for y in centers:
   U.add(Yvec(BALL1[y])-base)
   if balanced:U.add(2*base-Yvec(BALL2[y])-Yvec(np.array([y])))
  if balanced:
   for v in range(k):
    if not (selected>>v&1):continue
    x=int(W[v]@np.array([729,243,81,27,9,3,1]))
    for i in range(7):
     for a in range(3):
      if a==F[x,i]:continue
      Y=np.flatnonzero((D[x]==3)&(F[:,i]==a))
      U.add(base-Yvec(Y))
 print('anchor',anum,'k',k,'centers',len(centers),'boxes',len(boxes),'eq',len(E.b),'ub',len(U.b),'sec',round(time.monotonic()-t0,1),flush=True)
A=U.sparse();b=np.array(U.b);Q=E.sparse();q=np.array(E.b)
print('matrix',A.shape,A.nnz,Q.shape,Q.nnz,flush=True)
# Release Python dedup tables / object lists before the HiGHS call.
U.seen.clear();E.seen.clear();gc.collect()
from scipy.sparse import save_npz,vstack
from scipy.sparse.linalg import eigsh,ArpackNoConvergence
from pathlib import Path
# Save reproducible sparse matrices to local scratch; generation is fast.
cache=Path('scratch-cache')
save_npz(cache/f'four-point-{SIZE}-{mode}-A.npz',A)
save_npz(cache/f'four-point-{SIZE}-{mode}-Q.npz',Q)
np.savez(cache/f'four-point-{SIZE}-{mode}-rhs.npz',b=b,q=q)
if 'generate-only' in sys.argv:sys.exit(0)
bounds=[(0,1)]*nv;bounds[0]=(N/SIZE,N/SIZE);bounds[1]=(1,1)
obj=np.zeros(nv)
# Row generation rather than gigantic dense presolve.
active=np.zeros(A.shape[0],bool);active[:atomic]=True
active[atomic::97]=True
pcuts=[];pseen=set()
for step in range(60):
 I=np.flatnonzero(active);R=A[I]
 ub=b[I]
 if pcuts:
  R=vstack([R,csr_matrix(np.array(pcuts))],format='csr');ub=np.r_[ub,np.zeros(len(pcuts))]
 res=linprog(obj,A_ub=R,b_ub=ub,A_eq=Q,b_eq=q,bounds=bounds,method='highs-ds',options={'primal_feasibility_tolerance':1e-8,'dual_feasibility_tolerance':1e-8,'time_limit':180,'presolve':True})
 print('LP step',step,'rows',len(I),'PSD cuts',len(pcuts),'status',res.status,'sec',round(time.monotonic()-t0,2),flush=True)
 if not res.success:
  print('LP RESULT',res.status,res.message,flush=True)
  if res.status==2:
   save_npz(cache/f'four-point-{SIZE}-{mode}-infeasible-A.npz',R)
   np.savez(cache/f'four-point-{SIZE}-{mode}-infeasible-rhs.npz',b=ub,q=q)
  break
 v=res.x
 viol=A@v-b
 viol[active]=-np.inf
 k=np.flatnonzero(viol>1e-7)
 if len(k):
  best=k[np.argsort(-viol[k])[:2500]]
  active[best]=True
  print(' violated rows',len(k),'max',float(viol[best[0]]),'added',len(best),flush=True)
  continue
 np.save(cache/f'four-point-{SIZE}-{mode}-solution.npy',v)
 new=0;mins=[]
 # Conditional on a selected pair, matrix of indicators X_x X_y is PSD.
 # Every violated integer vector gives an exact linear moment cut.
 for d in range(3,8):
  path=cache/f'four-point-pair-d{d}.bin'
  if not path.exists():continue
  n,idx=np.fromfile(path,dtype=np.int32,count=2)
  mp=np.memmap(path,dtype=np.uint16,offset=8+4*int(n),shape=(int(n),int(n)),mode='r')
  ix=np.where(mp==65535,nv,mp).astype(np.uint16)
  M=np.r_[v,0.0][ix]
  try:ev,W=eigsh(M,k=3,which='SA',tol=1e-6,maxiter=500)
  except ArpackNoConvergence as er:
   ev=er.eigenvalues;W=er.eigenvectors
   if not len(ev):mins.append(None);continue
  mins.append(float(ev.min()))
  for a,x in zip(ev,W.T):
   if a>=-1e-7:continue
   z=np.rint(x*10000).astype(np.int64)
   r=-np.bincount(ix.ravel(),weights=(z[:,None]*z[None,:]).ravel(),minlength=nv+1)[:nv].astype(np.int64)
   g=max(1,int(np.gcd.reduce(np.abs(r))));r//=g
   if r@v>1e-7 and r.tobytes() not in pseen:pseen.add(r.tobytes());pcuts.append(r);new+=1
  del M,ix,mp
 print(' ALL LINEAR ROWS SAT; min pair eig',mins,'new PSD',new,flush=True)
 if not new:
  print('NO NEW CUTS, not a code or certified feasibility',flush=True);break
np.save(cache/f'four-point-{SIZE}-{mode}-psd-cuts.npy',np.asarray(pcuts,dtype=np.int64))
