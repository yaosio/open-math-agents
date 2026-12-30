"""Outer approximation of root-conditioned ternary Hamming PSD constraints.
All added PSD cuts use integer vectors; any eventual infeasibility must
be independently certified with a rational Farkas certificate.
Fixed size111, conditional on published mixed cap74 and equality balance. Global exact first/second moment RLT and switching constraints.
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
 r=np.bincount(O[i],minlength=n).astype(np.int64);r[pd[d]]-=111;add_eq(r,0)

low=False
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
for fixed,cap in [(1,37),(2,17),(3,9),(5,1)]:
 free=7-fixed
 for z1 in range(fixed+1):
  for z2 in range(free+1):
   z=[1]*z1+[0]*(fixed-z1)+[1]*z2+[0]*(free-z2);zz=sum(v*3**(6-j) for j,v in enumerate(z))
   for pattern in product(range(3),repeat=fixed):
    Y=np.flatnonzero(np.all(F[:,:fixed]==pattern,axis=1));conditional(zz,Y,cap)
# Additional exact RLT moment inequalities. Nonnegative products of
# radius-one hole indicators on both root-conditioned populations.
for a in range(8):
 for b in range(8-a):
  for c in range(8-a-b):
   for e in range(8-a-b-c):
    x=[1]*a+[0]*b+[1]*c+[1]*e+[0]*(7-a-b-c-e)
    z=[0]*a+[1]*b+[1]*c+[2]*e+[0]*(7-a-b-c-e)
    xx=sum(v*3**(6-j) for j,v in enumerate(x));zz=sum(v*3**(6-j) for j,v in enumerate(z))
    X=np.flatnonzero(D[xx]<=1);Y=np.flatnonzero(D[zz]<=1)
    p=np.bincount(wt[X],minlength=8)+np.bincount(wt[Y],minlength=8)
    m=np.bincount(O[np.ix_(X,Y)].ravel(),minlength=n).astype(np.int64)
    r=-m;r[pd]+=p;add_ub(r,1)
    t=np.bincount(D[np.ix_(X,Y)].ravel(),minlength=8)
    r=111*m;r[pd]-=111*(p+t);add_ub(r,2076-111*(len(X)+len(Y)))
if low:
 shell=np.flatnonzero(wt==3);ws=F[shell];flatM=O[np.ix_(shell,shell)].ravel()
 d2=np.bincount(flatM,minlength=n).astype(np.int64)
 a=(ws[:,0]!=0).astype(np.int64);m2=np.bincount(flatM,weights=(a[:,None]*a[None,:]).ravel(),minlength=n).astype(np.int64)*7
 # Independently enumerate necessary sorted omission profiles to verify
 # the quadratic concentration envelope.
 from itertools import combinations_with_replacement
 vmax=[-1]*17
 for q in combinations_with_replacement(range(13),7):
  t=sum(q)
  if t%3 or t>48:continue
  d=t//3
  if q[-1]>d or (d==16 and q!=(6,7,7,7,7,7,7)):continue
  ok=True
  for k in range(1,8):
   m=sum(q[7-k:]);p=comb(k,2)
   if m>d+4*p or 2*m>8*p+4*k*(7-k) or 3*(d-(t-m))>4*p:ok=False;break
  if ok:vmax[d]=max(vmax[d],sum((v-6)*(v-7) for v in q))
 assert vmax==[294,258,228,204,186,160,144,132,126,104,104,92,98,96,90,90,0],vmax
 assert all(4*v<=360*(16-d)-19*(16-d)*(15-d) for d,v in enumerate(vmax))
 r=4*m2+19*d2;r[pd[3]]-=385*s[3];add_ub(r,24)
 print('quadratic envelope exact',vmax,flush=True)
 # All low root slacks are nonnegative on every valid low-branch code.
 forms=[(16,np.ones(len(shell),dtype=np.int64))]
 for i in range(7):
  a=(ws[:,i]!=0).astype(np.int64);forms.extend([(87,5+a),(90,6-a)])
  for c in (1,2):forms.append((6,(ws[:,i]==c).astype(np.int64)))
 for cap,a in forms:
  exp=int(a.sum())
  # Condition on selected or unselected x; this is exact linear moment RLT.
  for z in reps:
   # Representative x plus all signed coordinate relations are covered
   # by including every coordinate and sign in forms.
   m=np.bincount(O[z,shell],weights=a,minlength=n).astype(np.int64)
   r=m.copy();r[pd[int(wt[z])]]-=cap;add_ub(r,0)
   r=-m;r[pd[3]]+=exp;r[pd[int(wt[z])]]+=cap;add_ub(r,cap)
   # Hole h_z times nonnegative root slack.
   Y=np.flatnonzero(D[z]<=1);b=np.bincount(wt[Y],minlength=8)
   m=np.bincount(O[np.ix_(shell,Y)].ravel(),weights=np.repeat(a,len(Y)),minlength=n).astype(np.int64)
   r=-m;r[pd[3]]+=exp;r[pd]+=cap*b;add_ub(r,cap)
 for i,(ca,a) in enumerate(forms):
  for cb,b in forms[i:]:
   m=np.bincount(flatM,weights=(a[:,None]*b[None,:]).ravel(),minlength=n).astype(np.int64)
   r=-m;r[pd[3]]+=ca*int(b.sum())+cb*int(a.sum());add_ub(r,ca*cb)

# Exact balance in every marginal in root-selected conditional population.
for x in reps:
 d=int(wt[x])
 axes=[0] if d==0 or d==7 else [0,6]
 for i in axes:
  for a in range(3):
   Y=np.flatnonzero(F[:,i]==a)
   r=np.bincount(O[x,Y],minlength=n).astype(np.int64);r[pd[d]]-=37;add_eq(r,0)
# B3 lower: 35 triple tables, each 111 across 27 cells, minimum 174 pairs.
r=row()
for d in range(8):
 if 7-d>=3:r[pd[d]]-=111*s[d]*comb(7-d,3)
add_ub(r,-2*6090)
def lower_linear(x,Y,coeff,cap):
 # Valid pointwise linear inequality sum coeff*selection >= cap.
 # Four RLT forms using root and arbitrary pivot x, conditioning on
 # both positive or negative selected indicators.
 d=int(wt[x])
 m=np.bincount(O[x,Y],weights=coeff,minlength=n).astype(np.int64)
 p=np.bincount(D[x,Y],weights=coeff,minlength=8).astype(np.int64)
 a=np.bincount(wt[Y],weights=coeff,minlength=8).astype(np.int64)
 # root selected, x selected
 r=-m;r[pd[d]]+=cap;add_ub(r,0)
 # root selected, x unselected
 r=m.copy();r[pd]-=a;r[pd[d]]-=cap;add_ub(r,-cap)
 # root unselected x selected, normalized by density of root
 r=m.copy();r[pd]-=p;r[pd[d]]-=cap;add_ub(r,-cap)
 # neither root nor x selected; normalize by |C|/2187, scale105.
 r=-111*m;r[pd]+=111*(a+p);r[pd[d]]+=111*cap
 add_ub(r,111*int(coeff.sum())-cap*(2187-222))
# Signed port coverage at every selected x: for all i and alternative symbols,
# sum of selected D3 neighbors with target symbol >= X[x]. Condition on
# root0 selected (and complementary population) directly.
for x in reps:
 d=int(wt[x]);axes=[0] if d==0 or d==7 else [0,6]
 for i in axes:
  for b in range(3):
   if b==F[x,i]:continue
   Y=np.flatnonzero((D[x]==3)&(F[:,i]==b))
   m=np.bincount(O[x,Y],minlength=n).astype(np.int64)
   p=np.bincount(D[x,Y],minlength=8)
   r=-m;r[pd[d]]+=1;add_ub(r,0)
   r=m;r[pd]-=p;r[pd[d]]-=1;add_ub(r,-1)
# Outside points have >=2 blockers, i.e. sum over radius2 + own indicator>=2.
# Ordered orbit reps of pivot x and tested center z.
for a in range(8):
 for b in range(8-a):
  for c in range(8-a-b):
   for e in range(8-a-b-c):
    x=[1]*a+[0]*b+[1]*c+[1]*e+[0]*(7-a-b-c-e)
    z=[0]*a+[1]*b+[1]*c+[2]*e+[0]*(7-a-b-c-e)
    xx=sum(v*3**(6-j) for j,v in enumerate(x));zz=sum(v*3**(6-j) for j,v in enumerate(z))
    Y=np.flatnonzero(D[zz]<=2);coef=np.ones(len(Y),np.int64);coef[Y==zz]=2
    lower_linear(xx,Y,coef,2)
# A pair of symbols at size111 contains74 words and is maximal,
# so no tail can be added to either side. The disjunction is a linear
# sum >=1. Ordered orbit reps on remaining six axes and fixed axis0.
for a in range(7):
 for b in range(7-a):
  for c in range(7-a-b):
   for e in range(7-a-b-c):
    fx=[1]*a+[0]*b+[1]*c+[1]*e+[0]*(6-a-b-c-e)
    fz=[0]*a+[1]*b+[1]*c+[2]*e+[0]*(6-a-b-c-e)
    z0=sum(v*3**(5-j) for j,v in enumerate(fz))
    tailhd=np.count_nonzero(F[:,1:]!=np.array(fz),axis=1)
    for xi in range(3):
     xx=xi*729+sum(v*3**(5-j) for j,v in enumerate(fx))
     for a0,b0 in [(0,1),(1,0),(1,2),(2,1)]:
      Y=np.flatnonzero(((F[:,0]==a0)&(tailhd<=2))|((F[:,0]==b0)&(tailhd<=1)))
      lower_linear(xx,Y,np.ones(len(Y),np.int64),1)
# Every subbox is a mixed code. Stabilizer of ordered root and pivot:
# on nonzero pivot axes all 7 nonempty symbol sets distinguishable;
# on zero pivot axes swap 1,2, reducing to 5 types.
from itertools import combinations_with_replacement as cwr
mixed = [
 [1,1,1,3,9,18,38,111],
 [1,1,2,6,12,33,74],
 [1,2,4,9,22,54],
 [2,3,6,18,42],
 [2,6,12,28],
 [4,8,22],
 [8,16],
 [16]
]
for d,x in enumerate(reps):
 axes1=np.flatnonzero(F[x]!=0)
 axes0=np.flatnonzero(F[x]==0)
 for p1 in cwr(range(1,8),d):
  for p0 in cwr((1,2,3,6,7),7-d):
   masks=np.empty(7,dtype=np.int8)
   masks[axes1]=p1;masks[axes0]=p0
   nn=sum(m==7 for m in masks);mm=sum(int(m).bit_count()==2 for m in masks)
   cap=mixed[mm][nn]
   if cap==111 or mm+nn<2:continue
   Y=np.flatnonzero(np.all((masks[None,:] & (1<<F))!=0,axis=1))
   assert len(Y)==2**mm*3**nn
   conditional(x,Y,cap)
 print('box pivot',d,'ub',len(ub),flush=True)
# A saturated maximum cardinality code is also optimal for weight
# w=1+1_{coordinate=color}: any <=110-word code has weight <=110+38,
# equal to 111+37. A saturated 74-word two-color slice is only
# known cardinality-optimal. Thus replacement of any
# independent target set cannot improve weight. Condition on the root
# selected and unselected to get necessary radial inequalities.
def weighted_hall(T,Y,w):
 k=int(w[T].sum());r=row()
 r[pd]=-np.bincount(wt[Y],weights=w[Y],minlength=8).astype(np.int64)
 add_ub(r,-k)
 r=-111*r;add_ub(r,111*int(w[Y].sum())-(2187-111)*k)
for a in range(8):
 for b in range(8-a):
  for c in range(8-a-b):
   for e in range(8-a-b-c):
    if a+b+e<3:continue
    x=[1]*a+[0]*b+[1]*c+[1]*e+[0]*(7-a-b-c-e)
    z=[0]*a+[1]*b+[1]*c+[2]*e+[0]*(7-a-b-c-e)
    xx=sum(v*3**(6-j) for j,v in enumerate(x));zz=sum(v*3**(6-j) for j,v in enumerate(z))
    T=np.array([xx,zz]);Y=np.flatnonzero((D[xx]<=2)|(D[zz]<=2))
    w=np.ones(N,np.int64);weighted_hall(T,Y,w)
    for i in range(7):
     for k in range(3):
      w=1+(F[:,i]==k).astype(np.int64);weighted_hall(T,Y,w)
     for excluded in range(3):
      if excluded in (F[xx,i],F[zz,i]):continue
      Yb=Y[F[Y,i]!=excluded]
      weighted_hall(T,Yb,np.ones(N,np.int64))
print('weighted Hall pair cuts',len(ub),flush=True)
print('global 111 constraints',len(eq),len(ub),flush=True)
# Load existing independently computed integer-vector cuts if available.
if len(sys.argv)>2:
 for k in json.load(open(sys.argv[2])):
  r=np.array(k['coeff'],dtype=np.int64);assert len(r)==n;add_ub(r,0)
print('eq',len(eq),'ub',len(ub),'low',low,flush=True)
# Exact sign-flip block decomposition: local + eigenspace span e0,e1+e2,
# - eigenspace span e1-e2. Tensor blocks indexed by antisymmetric
# coordinate subset; permutations identify equal subset cardinalities.
blocks=[]
for k in range(8):
 size=2**(7-k);I=np.flatnonzero(np.all(F[:,:k]!=0,axis=1)) if k else np.arange(N)
 X=F[I];col=(X[:,k:]!=0)@np.array([2**j for j in range(7-k)],dtype=np.int64) if k<7 else np.zeros(len(I),np.int64)
 sign=np.prod(np.where(X[:,:k]==2,-1,1),axis=1,dtype=np.int64) if k else np.ones(len(I),np.int64)
 norm=np.bincount(col,minlength=size).astype(float);assert np.all(norm>0)
 pos=(col[:,None]*size+col[None,:]).astype(np.int64);w=(sign[:,None]*sign[None,:]).ravel()
 O1=O[np.ix_(I,I)];P1=np.array(pd,dtype=np.int64)[D[np.ix_(I,I)]]
 def coeff(z):return np.bincount((pos*n+z).ravel(),weights=w,minlength=size*size*n).astype(np.int64).reshape(size,size,n)
 BM=coeff(O1);BP=coeff(P1)
 # Independently compare one integral test per block using the original
 # full matrix indexing, not the sign-block accumulation formula.
 v=np.array([(i%5)-2 for i in range(size)],dtype=np.int64);u=sign*v[col]
 full=np.zeros(n,np.int64);np.add.at(full,O1.ravel(),(u[:,None]*u[None,:]).ravel())
 assert np.array_equal(full,np.einsum('i,ijk,j->k',v,BM,v,dtype=np.int64))
 blocks.append((BM,BP-BM,norm))
 print('block',k,'dimension',size,'multiplicity',comb(7,k),flush=True)
t0=time.monotonic();cuts=[]
objective=np.zeros(n);objective[pd[3]]=1
for step in range(300):
 A=np.array(ub);b=np.array(bu);E=np.array(eq);f=np.array(be);sc=np.maximum(1,np.max(np.abs(A),axis=1));se=np.maximum(1,np.max(np.abs(E),axis=1));res=linprog(objective,A_eq=E/se[:,None],b_eq=f/se,A_ub=A/sc[:,None],b_ub=b/sc,bounds=bounds,method='highs',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
 if not res.success:
  print('LP status',res.status,res.message,'step',step,'sec',time.monotonic()-t0,flush=True)
  np.savez('/tmp/a373-root-psd-111-hall-infeasible-data.npz',eq=np.array(eq),be=np.array(be),ub=np.array(ub),bu=np.array(bu),bounds=np.array(bounds),keys=keys)
  break
 v=res.x;new=0;mins=[0.,0.]
 candidates=[]
 for k,(BM,BC,norm) in enumerate(blocks):
  inv=1/np.sqrt(norm)
  for typ,B in enumerate((BM,BC)):
   Q=np.tensordot(B,v,axes=(2,0))*inv[:,None]*inv[None,:]
   ev,U=np.linalg.eigh(Q);mins[typ]=min(mins[typ],float(ev[0]))
   for j,z in enumerate(ev):
    if z>=-1e-7:break
    x=np.rint(U[:,j]*inv*100000).astype(np.int64)
    r=-np.einsum('i,ijk,j->k',x,B,x,dtype=np.int64);g=np.gcd.reduce(np.abs(r));r//=max(1,g)
    if float(r@v)>1e-7:candidates.append((float(z),k,typ,x,r,int(g)))
 for z,k,typ,x,r,g in sorted(candidates,key=lambda z:z[0])[:40]:
  before=len(ub);add_ub(r,0)
  if len(ub)>before:new+=1;cuts.append(dict(block=k,kind=typ,x=x.tolist(),g=g,eigen=z,coeff=r.tolist()))
 print('step',step,'min eig',mins,'new',new,'ub',len(ub),'E3 lower float',111*s[3]*v[pd[3]]/2,'sec',round(time.monotonic()-t0,3),flush=True)
 if step%10==0 or not new:
  json.dump(cuts,open('/tmp/a373-root-psd-111-hall-cuts.json','w'))
  np.savez('/tmp/a373-root-psd-111-hall-lp.npz',eq=np.array(eq),be=np.array(be),ub=np.array(ub),bu=np.array(bu),bounds=np.array(bounds),keys=keys,objective=objective)
 if not new:print('NO NEW CUTS, NOT a certified feasible code',flush=True);break
json.dump(cuts,open('/tmp/a373-root-psd-111-hall-cuts.json','w'))
