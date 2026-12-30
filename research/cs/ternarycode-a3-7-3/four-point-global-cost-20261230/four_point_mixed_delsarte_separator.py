"""Global degree-four products of all mixed association-scheme Delsarte
forms in each box, aggregated over exact four-point orbits. Valid for
any code size, without conditional premises beyond min distance.
"""
import numpy as np,sys,itertools
from pathlib import Path
from fractions import Fraction
from math import comb,gcd,lcm
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v)
known=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());known.append(Fraction(2187*n,99*a))
den=lcm(*(a.denominator for a in known));vi=np.array([int(a*den) for a in known],dtype=object)
w=list(map(int,open('/tmp/a373-switched-99-codes.txt').readlines()[1].split()));F=[]
for x in w:
 t=[]
 for j in range(7):t.append(x%3);x//=3
 F.append(t[::-1])
F=np.array(F);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
def kr(n,q,k,d):
 return sum((-1)**j*(q-1)**(k-j)*comb(d,j)*comb(n-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=n-d)
rows=[];seen=set()
for r,b in [(0,2),(0,3),(1,1),(2,0),(0,4)]:
 path=cache/f'four-point-mixed-delsarte-{r}-{b}.bin';t=7-r-b
 if not path.exists():continue
 n,m=np.fromfile(path,dtype=np.int32,count=2);assert n==nv and m==(b+1)*(t+1)
 T=np.memmap(path,dtype=np.int64,offset=8,mode='r',shape=(nv,m,m))
 # Direct known99 aggregate validation on each box family, without orbit indexing.
 Q=np.zeros((m,m),np.int64)
 feat=np.array([[[kr(b,2,j,x)*kr(t,3,k,y) for j in range(b+1) for k in range(t+1)] for y in range(t+1)] for x in range(b+1)],np.int64)
 for I in itertools.combinations(range(7),r):
  for J in itertools.combinations([j for j in range(7) if j not in I],b):
   DB=np.count_nonzero(F[:,None,J]!=F[None,:,J],axis=2) if J else np.zeros_like(D)
   DT=D-DB
   for x in itertools.product(range(3),repeat=r):
    for y in itertools.product(range(3),repeat=b):
     z=np.ones(len(F),bool)
     for j,a in zip(I,x):z&=F[:,j]==a
     for j,a in zip(J,y):z&=F[:,j]!=a
     X=np.flatnonzero(z)
     values=feat[DB[np.ix_(X,X)],DT[np.ix_(X,X)]].sum(axis=(0,1))
     assert np.all(values>=0),(r,b,values)
     Q+=values[:,None]*values[None,:]
 exact=np.tensordot(vi,np.asarray(T,dtype=object),axes=(0,0))
 assert all(Fraction(int(a),den)==Fraction(2187*int(z),99) for a,z in zip(exact.ravel(),Q.ravel()))
 P=np.tensordot(v,T,axes=(0,0));scale=1./np.sqrt(np.maximum(1,np.abs(np.diag(P))))
 Pn=P*scale[:,None]*scale[None,:];ev,W=np.linalg.eigh(Pn)
 old=len(rows)
 def add(r):
  g=0
  for z in r:g=gcd(g,int(z))
  if not g:return
  r=np.array([int(z)//g for z in r],np.int64)
  if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
 for i in range(m):
  for j in range(i,m):
   if Pn[i,j]<-1e-8:add(-T[:,i,j])
 for a,x in zip(ev,W.T):
  if a>=-1e-8:continue
  z=x*scale;z=np.rint(z/np.max(np.abs(z))*1000).astype(np.int64)
  ids=np.flatnonzero(z)
  row=-sum(int(z[i])*int(z[j])*T[:,i,j].astype(object) for i in ids for j in ids)
  add(row)
 print('family',r,b,'exact known99 PASS','min PSD eigen',float(ev.min()),'min product normalized',float(Pn.min()),'new',len(rows)-old,flush=True)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-mixed-delsarte-cuts.npz',R);print('RESULT',R.shape,'max coeff',max([0]+[abs(int(a)) for a in R.data]),flush=True)
