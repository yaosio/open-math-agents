"""Higher marked-coordinate pair histogram covariance and products of
summed mixed Delsarte slacks, exact from degree-four code-set orbit census.
For h marked ordered axes, features are counts of pairs at distance d
and difference bitmask on those axes. Average over all ordered axes.
"""
import numpy as np,sys,itertools
from pathlib import Path
from fractions import Fraction as Q
from math import comb,gcd,lcm
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];h=int(sys.argv[3]);assert h in (2,3)
cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}';N=2187;K=comb(M,2)
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);s=1<<h;m=1+5*s
axes=np.array(list(itertools.permutations(range(7),h)));na=len(axes);powers=1<<np.arange(h)
T=np.zeros((nv,m,m),np.int64)
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split());pairs=[(a,b) for a in range(k) for b in range(a)];ds=rest[:len(pairs)];W=np.array(rest[len(pairs):]).reshape(k,7)
 if k==0:T[i,0,0]=amb;continue
 if k<2:continue
 labels=[1+s*(d-3)+(W[a,axes]!=W[b,axes])@powers for (a,b),d in zip(pairs,ds)]
 R=np.zeros((m,m),np.int64)
 if k==2:
  c=np.bincount(labels[0],minlength=m);R[0,:]+=c;R[:,0]+=c
 for (p,x),(q,y) in itertools.product(zip(pairs,labels),repeat=2):
  if len(set(p+q))==k:R+=np.bincount(x*m+y,minlength=m*m).reshape(m,m)
 assert np.all((R*amb)%na==0);T[i]=R*amb//na
assert np.array_equal(T,T.transpose(0,2,1))
# Independent direct census on all marked axes of a real99 code.
q=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());q.append(Q(2187*n,99*a))
den=lcm(*(z.denominator for z in q));vv=np.array([int(z*den) for z in q],object)
w=list(map(int,open('/tmp/a373-switched-99-codes.txt').readlines()[1].split()));F=[]
for x in w:
 t=[]
 for j in range(7):t.append(x%3);x//=3
 F.append(t[::-1])
F=np.array(F);H=np.zeros((na,m),np.int64);H[:,0]=1
for i in range(len(F)):
 for j in range(i):
  diff=F[i]!=F[j];d=int(diff.sum());label=1+s*(d-3)+diff[axes]@powers
  H[np.arange(na),label]+=1
exact=np.tensordot(vv,T.astype(object),axes=(0,0));direct=H.T@H
assert all(Q(int(z),den)==Q(2187*int(u),99*na) for z,u in zip(exact.ravel(),direct.ravel()))
print('marked axis exact real99 PASS',h,'features',m,flush=True)
P=np.tensordot(v,T,axes=(0,0));scale=np.array([1]+[1/K]*(m-1));ev,W=np.linalg.eigh(P*scale[:,None]*scale[None,:]);print('min PSD eigen',float(ev.min()),flush=True)
rows=[];seen=set();maxt=int(np.max(np.abs(T)))
def add(c,d):
 i=np.flatnonzero(c);j=np.flatnonzero(d)
 if maxt*sum(abs(int(z)) for z in c)*sum(abs(int(z)) for z in d) < 2**62:
  r=-np.einsum('i,vij,j->v',c,T,d,dtype=np.int64)
 else:r=-sum(int(c[x])*int(d[y])*T[:,x,y].astype(object) for x in i for y in j)
 if not np.any(r):return
 g=0
 for z in r:g=gcd(g,int(z))
 r=np.array([int(z)//max(1,g) for z in r],np.int64)
 if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
for a,x in zip(ev,W.T):
 if a<-1e-9:
  c=np.rint(x*scale*K*100).astype(np.int64);add(c,c)
forms=[]
for i in range(1,m):
 a=np.zeros(m,np.int64);a[i]=1;forms.append(a)
def kr(n,q,k,d):
 if d>n:return 0
 return sum((-1)**j*(q-1)**(k-j)*comb(d,j)*comb(n-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=n-d)
# Sum every mixed Delsarte form over all symbol choices of boxes with
# marked axes fixed/binary/free. For pair feature of marked mask u, fixed
# positions must agree; binary color-subset multiplicity is 2 per same.
for pattern in itertools.product((0,1,2),repeat=h): # free, fixed, binary
 fixed=sum((1<<i) for i,a in enumerate(pattern) if a==1);binary=sum((1<<i) for i,a in enumerate(pattern) if a==2)
 b=binary.bit_count();t=7-fixed.bit_count()-b
 for j in range(b+1):
  for k in range(t+1):
   if j==0 and k==0:continue
   a=np.zeros(m,np.int64);a[0]=M*(1<<b)*kr(b,2,j,0)*kr(t,3,k,0)
   for d in range(3,8):
    for u in range(s):
     if u&fixed:continue
     db=(u&binary).bit_count();dt=d-db
     a[1+s*(d-3)+u]=2*(1<<(b-db))*kr(b,2,j,db)*kr(t,3,k,dt)
   # Skip identically zero actual features where d exceeds 7 minus
   # marked agreements; those moments are identically zero in tensor.
   forms.append(a)
# Nonnegative product forms; only material violations added.
Ff=np.array(forms);Ff=Ff//np.maximum(1,np.gcd.reduce(np.abs(Ff),axis=1))[:,None];Ff=np.unique(Ff,axis=0)
Z=Ff@P@Ff.T;scale2=1./np.sqrt(np.maximum(1,np.abs(np.diag(Z))));Zn=Z*scale2[:,None]*scale2[None,:]
ids=np.argwhere(np.triu(Zn)<-1e-8)
if len(ids):
 zvals=Zn[ids[:,0],ids[:,1]];_,ii=np.unique(np.round(zvals,10),return_index=True)
 for i,j in ids[ii[:300]]:add(Ff[i],Ff[j])
print('Delsarte forms',len(forms),'negative products',len(ids),flush=True)
# Integer rounding on count of pairs agreeing in any subset of marked axes.
for mask in range(1,s):
 for d0 in (0,3,4,5,6,7):
  a=np.zeros(m,np.int64)
  for d in range(3,8):
   if d0 and d!=d0:continue
   for u in range(s):
    if not u&mask:a[1+s*(d-3)+u]=1
  mu=a@P[:,0]/P[0,0];k=int(np.floor(mu));x=a.copy();y=a.copy();x[0]=-k;y[0]=-k-1
  if x@P@y<-1e-6:add(x,y)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+f'-marked{h}-cuts.npz',R);print('RESULT',R.shape,'max abs coeff',max([0]+[abs(int(z)) for z in R.data]),flush=True)
