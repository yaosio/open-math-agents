"""Outer approximation of root-conditioned ternary Hamming PSD constraints.
All added PSD cuts use integer vectors; any eventual infeasibility must
be independently certified with a rational Farkas certificate.
Fixed size100, optional low maximum distance-three degree16 branch.
"""
from itertools import product,combinations
from math import comb
from collections import Counter
import numpy as np,time,json,sys
from scipy.optimize import linprog
from scipy.sparse.linalg import eigsh
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);N=len(F);wt=np.count_nonzero(F,axis=1)
A=np.zeros((N,N),np.uint8);B=A.copy();C=A.copy();E=A.copy()
for i in range(7):
 x=F[:,i,None];y=F[None,:,i]
 A+=((x!=0)&(y==0));B+=((x==0)&(y!=0));C+=((x!=0)&(x==y));E+=((x!=0)&(y!=0)&(x!=y))
lo=np.minimum(np.minimum(A,B),C);hi=np.maximum(np.maximum(A,B),C);mid=A+B+C-lo-hi
key=lo.astype(np.int32)+8*mid.astype(np.int32)+64*hi.astype(np.int32)+512*E.astype(np.int32)
keys,O=np.unique(key,return_inverse=True);O=O.reshape(N,N).astype(np.int16);n=len(keys)
D=(A+B+E).astype(np.int8);del A,B,C,E,key,lo,hi,mid
reps=[int(np.flatnonzero(wt==d)[0]) for d in range(8)]
pd=[int(O[0,i]) for i in reps];s=[comb(7,d)*2**d for d in range(8)]
print('orbits',n,'pd',pd,flush=True)
assert np.array_equal(O,O.T)
def row():return np.zeros(n,np.int64)
eq=[];be=[];ub=[];bu=[];seen=set()
def add_eq(r,b):eq.append(r);be.append(b)
def add_ub(r,b):
 k=(r.tobytes(),b)
 if k not in seen:seen.add(k);ub.append(r);bu.append(b)
bounds=[(0,1)]*n
for j,k in enumerate(keys):
 a=k%8;b=k//8%8;c=k//64%8;e=k//512%8
 ds=[a+b+e,a+c+e,b+c+e]
 if any(d in (1,2) for d in ds):bounds[j]=(0,0);continue
 for d in set(ds):
  r=row();r[j]+=1;r[pd[d]]-=1;add_ub(r,0)
 for u,v in combinations(ds,2):
  r=row();r[j]-=1;r[pd[u]]+=1;r[pd[v]]+=1;add_ub(r,1)
bounds[pd[0]]=(1,1)
for i,d in zip(reps,range(8)):
 r=np.bincount(O[i],minlength=n).astype(np.int64);r[pd[d]]-=100;add_eq(r,0)
r=row();r[pd[3]]=-100*s[3];add_ub(r,-1538)
low=(len(sys.argv)>1 and sys.argv[1]=='low')
if low:
 r=row();r[pd[3]]=s[3];add_ub(r,16)
 shell=np.flatnonzero(wt==3)
 for x,d in zip(reps,range(8)):
  r=np.bincount(O[x,shell],minlength=n).astype(np.int64);r[pd[d]]-=16;add_ub(r,0)
  r=-r;r[pd[3]]+=s[3];add_ub(r,16)
  for i in ([0] if d==0 else [0] if d==7 else [0,6]):
   # both representative coordinate types, if available
   r=5*np.bincount(O[x,shell],minlength=n).astype(np.int64)+np.bincount(O[x,shell[F[shell,i]!=0]],minlength=n).astype(np.int64);r[pd[d]]-=87;add_ub(r,0)
 # Integer second-moment constraints on root D3 degree.
 r=np.bincount(O[np.ix_(shell,shell)].ravel(),minlength=n).astype(np.int64);r[pd[3]]-=16*s[3];add_ub(r,0)
 r=-r;r[pd[3]]+=15*s[3];add_ub(r,240)
# Delsarte linear positivity.
for k in range(1,8):
 r=row()
 for d in range(8):
  kraw=sum((-1)**j*2**(k-j)*comb(d,j)*comb(7-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=7-d)
  r[pd[d]]-=s[d]*kraw
 add_ub(r,0)
def conditional(z,Y,cap):
 # selected root conditional packing plus complement conditional packing.
 c=np.bincount(O[z,Y],minlength=n).astype(np.int64);p=np.bincount(D[z,Y],minlength=8)
 r=c.copy();r[pd[int(wt[z])]]-=cap;add_ub(r,0)
 r=-c;r[pd]+=p;r[pd[int(wt[z])]]+=cap;add_ub(r,cap)
# All 5-category ordered orbits of (ball center, z).
for a in range(8):
 for b in range(8-a):
  for c in range(8-a-b):
   for e in range(8-a-b-c):
    x=[1]*a+[0]*b+[1]*c+[1]*e+[0]*(7-a-b-c-e)
    z=[0]*a+[1]*b+[1]*c+[2]*e+[0]*(7-a-b-c-e)
    xx=sum(v*3**(6-j) for j,v in enumerate(x));zz=sum(v*3**(6-j) for j,v in enumerate(z))
    Y=np.flatnonzero(D[xx]<=1);conditional(zz,Y,1)
# Conditional cell caps, including one-coordinate/ two-coordinate slices.
for fixed,cap in [(1,38),(2,18),(5,1)]:
 free=7-fixed
 for z1 in range(fixed+1):
  for z2 in range(free+1):
   z=[1]*z1+[0]*(fixed-z1)+[1]*z2+[0]*(free-z2);zz=sum(v*3**(6-j) for j,v in enumerate(z))
   for pattern in product(range(3),repeat=fixed):
    Y=np.flatnonzero(np.all(F[:,:fixed]==pattern,axis=1));conditional(zz,Y,cap)
print('eq',len(eq),'ub',len(ub),'low',low,flush=True)
# exact PSD separator coefficients from integral rounded eigenvectors.
flat=O.ravel();dist=D.ravel();t0=time.monotonic();cuts=[]
for step in range(100):
 res=linprog(np.zeros(n),A_eq=np.array(eq),b_eq=np.array(be),A_ub=np.array(ub),b_ub=np.array(bu),bounds=bounds,method='highs')
 if not res.success:
  print('LP status',res.status,res.message,'step',step,'sec',time.monotonic()-t0,flush=True)
  np.savez('/tmp/a373-root-psd-infeasible-data.npz',eq=np.array(eq),be=np.array(be),ub=np.array(ub),bu=np.array(bu),bounds=np.array(bounds),keys=keys)
  break
 v=res.x;MM=v[O];PP=v[pd][D];new=0;mins=[]
 for kind,Q in [('root',MM),('complement',PP-MM)]:
  try:
   ev,vec=eigsh(Q,k=6,which='SA',tol=1e-5,maxiter=600)
  except Exception as e:
   print('eigsh failure',kind,type(e).__name__,flush=True);continue
  mins.append(float(min(ev)))
  for j,z in enumerate(ev):
   if z>=-1e-7:continue
   x=np.rint(vec[:,j]*10000).astype(np.int64);prod=(x[:,None]*x[None,:]).ravel()
   # exact integer accumulation, no float coefficients in the cut
   coef=np.zeros(n,dtype=np.int64);np.add.at(coef,flat,prod)
   if kind=='root':r=-coef
   else:
    r=coef.copy();p=np.zeros(8,np.int64);np.add.at(p,dist,prod);r[pd]-=p
   g=np.gcd.reduce(np.abs(r));r//=max(1,g)
   if float(r@v)<=1e-7:continue
   before=len(ub);add_ub(r,0)
   if len(ub)>before:new+=1;cuts.append(dict(kind=kind,x=x.tolist(),g=int(g),eigen=float(z),coeff=r.tolist()))
 print('step',step,'min eig',mins,'new',new,'ub',len(ub),'E3',100*s[3]*v[pd[3]]/2,'sec',round(time.monotonic()-t0,2),flush=True)
 Path=None
 if step%5==0:
  json.dump(cuts,open('/tmp/a373-root-psd-cuts.json','w'))
 if not new:print('NO NEW CUTS, NOT a certified feasible code',flush=True);break
json.dump(cuts,open('/tmp/a373-root-psd-cuts.json','w'))
