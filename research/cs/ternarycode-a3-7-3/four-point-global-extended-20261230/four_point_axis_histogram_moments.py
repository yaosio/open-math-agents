"""Global moments of pair-distance counts with one marked coordinate.
The ten features count pairs of each distance 3..7, same/different on the
marked axis. All rows are exact necessary four-point moment inequalities.
"""
import numpy as np,sys
from itertools import product
from math import comb,gcd
from fractions import Fraction
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}';N=2187;K=comb(M,2)
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);T=np.zeros((11,11,nv),np.int64)
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split());pairs=[(a,b) for a in range(k) for b in range(a)];ds=rest[:len(pairs)];W=np.array(rest[len(pairs):]).reshape(k,7)
 if k==0:T[0,0,i]=amb
 if k<2:continue
 labels=[1+2*(d-3)+(W[a]!=W[b]).astype(np.int64) for (a,b),d in zip(pairs,ds)]
 R=np.zeros((11,11),np.int64)
 if k==2:
  for x in labels[0]:R[0,x]+=1;R[x,0]+=1
 for (a,x),(b,y) in product(zip(pairs,labels),repeat=2):
  if len(set(a+b))!=k:continue
  for z,w in zip(x,y):R[z,w]+=1
 assert np.all((amb*R)%7==0)
 T[:,:,i]=amb*R//7
assert np.array_equal(T,T.transpose(1,0,2))
# Check exact moments against direct seven coordinate histograms of known99.
q=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());q.append(Fraction(2187*n,99*a))
exact=[[sum(int(a)*b for a,b in zip(T[i,j],q)) for j in range(11)] for i in range(11)]
w=list(map(int,open('/tmp/a373-switched-99-codes.txt').readlines()[1].split()));F=[];assert len(w)==99
for x in w:
 t=[]
 for j in range(7):t.append(x%3);x//=3
 F.append(t[::-1])
F=np.array(F);h=np.zeros((7,11),np.int64);h[:,0]=1
for i in range(99):
 for j in range(i):
  diff=(F[i]!=F[j]).astype(np.int64);d=int(diff.sum())
  for a,t in enumerate(diff):h[a,1+2*(d-3)+t]+=1
assert all(exact[i][j]==Fraction(2187,99*7)*int(h[:,i]@h[:,j]) for i in range(11) for j in range(11))
print('exact known99 axis histogram moment census PASS',flush=True)
P=T@v;scale=np.array([1]+[1/K]*10);ev,W=np.linalg.eigh(P*scale[:,None]*scale[None,:]);print('axis histogram eigen min',float(ev.min()),flush=True)
rows=[];seen=set()
def add(c,d):
 r=-sum(int(c[i])*int(d[j])*T[i,j].astype(object) for i in range(11) for j in range(11) if c[i] and d[j])
 if not np.any(r):return
 g=0
 for x in r:g=gcd(g,int(x))
 r=np.array([int(x)//max(1,g) for x in r],np.int64)
 if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
for a,x in zip(ev,W.T):
 if a<-1e-9:
  c=np.rint(x*scale*(K*100)).astype(np.int64);add(c,c)
forms=[]
for i in range(1,11):
 a=np.zeros(11,np.int64);a[i]=1;forms.append(a)
 b=-a.copy();b[0]=K;forms.append(b)
def kr(k,n,d):
 if d<0 or d>n:return 0
 return sum((-1)**j*2**(k-j)*comb(d,j)*comb(n-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=n-d)
for k in range(1,7):
 a=np.zeros(11,np.int64);a[0]=M*kr(k,6,0)
 for d in range(3,8):a[1+2*(d-3)]=2*kr(k,6,d)
 forms.append(a)
for k in range(7):
 for b in range(2):
  if k==0 and b==0:continue
  a=np.zeros(11,np.int64);a[0]=2*M*kr(k,6,0)
  for d in range(3,8):
   a[1+2*(d-3)]=4*kr(k,6,d);a[2+2*(d-3)]=2*(-1)**b*kr(k,6,d-1)
  forms.append(a)
if M==111 or (M==105 and mode!='pub'):
 # each coordinate has three equally sized color classes, so the total
 # differing-axis pair count is deterministic, and signed ports saturated.
 l=np.zeros(11,np.int64);l[0]=-3*(M//3)**2;l[2::2]=1
 for i in range(11):
  a=np.zeros(11,np.int64);a[i]=1
  val=l@P@a
  if abs(val)>1e-6:add(l if val<0 else -l,a)
 a=np.zeros(11,np.int64);a[0]=-M;a[2]=1;forms.append(a)
for i,x in enumerate(forms):
 for y in forms[i:]:
  if x@P@y<-1e-5:add(x,y)
# Integer rounding individually and for pairs of distance categories.
for i in range(1,11):
 for j in range(i,11):
  for sign in (1,-1):
   a=np.zeros(11,np.int64);a[i]+=1
   if j!=i:a[j]+=sign
   k=int(np.floor(a@P[:,0]/P[0,0]));x=a.copy();y=a.copy();x[0]=-k;y[0]=-k-1
   if x@P@y<-1e-6:add(x,y)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv))
print('RESULT',R.shape,'violations',int(np.sum(R@v>1e-7)),'max abs coeff',max([0]+[abs(int(x)) for x in R.data]),flush=True)
save_npz(str(prefix)+'-axis-histogram-cuts.npz',R)
