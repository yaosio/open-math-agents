"""Global second moments of distance histograms, using four-point orbits.
Every histogram is a vector of five integer counts E_3,...,E_7.
The full second-moment matrix is a linear function of orbit moments.
Includes global integer rounding and products of exact Delsarte slacks.
"""
import numpy as np,sys
from itertools import combinations,product
from math import comb,gcd
from fractions import Fraction
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}';N=2187;K=comb(M,2)
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);T=np.zeros((6,6,nv),np.int64)
for line in open('/tmp/a373-four-point-ambient.txt'):
 i,k,amb,*ds=map(int,line.split())
 if k==0:T[0,0,i]=amb
 if k<2:continue
 pairs=[(a,b) for a in range(k) for b in range(a)];assert len(pairs)==len(ds)
 if k==2:T[0,ds[0]-2,i]=T[ds[0]-2,0,i]=amb
 for (a,d),(b,e) in product(zip(pairs,ds),repeat=2):
  if len(set(a+b))!=k:continue
  T[d-2,e-2,i]+=amb
assert np.array_equal(T,T.transpose(1,0,2))
# Independent exact census check: isometries of a fixed real code have
# deterministic distance histogram, hence rank-one second moments.
q=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());q.append(Fraction(2187*n,99*a))
exact=[[sum(int(a)*b for a,b in zip(T[i,j],q)) for j in range(6)] for i in range(6)]
assert all(exact[i][j]*exact[0][0]==exact[i][0]*exact[0][j] for i in range(6) for j in range(6))
print('exact known99 histogram rank-one PASS', [exact[0][j]/exact[0][0] for j in range(1,6)],flush=True)
P=T@v
print('candidate histogram mean',P[0,1:]/P[0,0],flush=True)
rows=[];seen=set()
def add(c,d):
 # minus inner product of the two linear forms in the moment matrix
 r=-sum(int(c[i])*int(d[j])*T[i,j].astype(object) for i in range(6) for j in range(6) if c[i] and d[j])
 if not np.any(r):return
 g=0
 for x in r:g=gcd(g,int(x))
 r=np.array([int(x)//max(1,g) for x in r],np.int64)
 if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
# Scaled eigenvectors for any linear combination of global histogram counts.
scale=np.array([1]+[1/K]*5);ev,W=np.linalg.eigh(P*scale[:,None]*scale[None,:])
print('normalized eigenvalues',ev,flush=True)
for a,x in zip(ev,W.T):
 if a<-1e-9:
  c=np.rint(x*scale*(K*100)).astype(np.int64);add(c,c)
# All products of known valid linear Delsarte slacks.
forms=[]
for i in range(1,6):
 a=np.zeros(6,np.int64);a[i]=1;forms.append(a)
 b=-a.copy();b[0]=K;forms.append(b)
for k in range(1,8):
 a=np.zeros(6,np.int64);a[0]=M*2**k*comb(7,k)
 for d in range(3,8):a[d-2]=2*sum((-1)**j*2**(k-j)*comb(d,j)*comb(7-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=7-d)
 forms.append(a)
if M in (100,111):
 a=np.array([-(4836 if M==100 else 6090)]+[comb(7-d,3) if 7-d>=3 else 0 for d in range(3,8)],np.int64);forms.append(a)
for i,x in enumerate(forms):
 for y in forms[i:]:
  if x@P@y < -1e-5:add(x,y)
# Integer rounding of pair counts plus small integer combinations.
for coeff in product(range(-2,3),repeat=5):
 if not any(coeff):continue
 # quotient by sign and common translation of the known deterministic total.
 if next(z for z in coeff if z)!=abs(next(z for z in coeff if z)) or min(coeff)!=0:continue
 a=np.array((0,)+coeff,np.int64);mu=(a@P[:,0])/P[0,0];k=int(np.floor(mu));x=a.copy();y=a.copy();x[0]=-k;y[0]=-k-1
 if x@P@y < -1e-6:add(x,y)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv))
print('RESULT',R.shape,'violations',int(np.sum(R@v>1e-7)),'max abs coefficient',max([0]+[abs(int(x)) for x in R.data]),flush=True)
save_npz(str(prefix)+'-histogram-cuts.npz',R)
