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
    r=100*m;r[pd]-=100*(p+t);add_ub(r,2087-100*(len(X)+len(Y)))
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
 # Signed-port concentration profile bounds. Independently verify generic
 # necessary packing profile sweep on sorted degrees over 14 signed ports.
 vmaxQ=[-1]*17;vminQ=[10000]*17
 for q in combinations_with_replacement(range(7),14):
  t=sum(q)
  if t%3 or t>45:continue
  d=t//3
  if q[-1]>d:continue
  ok=True
  for k in range(1,15):
   z=sum(q[14-k:]);p=comb(k,2)-max(0,k-7)
   if z>d+p or 2*z>3*d+p or 3*z-6*d>p or 2*z>2*p+sum(min(2*x,k) for x in q[:14-k]):ok=False;break
  if ok:
   z=sum(x*x for x in q);vmaxQ[d]=max(vmaxQ[d],z);vminQ[d]=min(vminQ[d],z)
 # Exact local low-root profile classification from prior audited result.
 from itertools import combinations_with_replacement
 P=[a+(b,) for a,b in product(combinations_with_replacement((1,2,3),6),range(4))]
 valid=[]
 for l in open('/tmp/a373-low-sign-core-solver.log'):
  q=l.split()
  if len(q)>1 and q[1]=='SAT':valid.append(P[int(q[0])])
 assert len(valid)==48
 vals=[sum(k*k+(d-k)**2 for k,d in zip(q,[7]*6+[6])) for q in valid]
 vmaxQ[16]=max(vals);vminQ[16]=min(vals)
 assert vmaxQ==[0,3,8,15,24,35,48,63,72,87,104,123,136,153,172,195,204],vmaxQ
 assert vminQ==[0,3,6,9,12,17,26,35,44,53,66,81,96,111,126,147,168],vminQ
 assert all(4*q+d*d<=67*d and 11*q<=5*d*d+68*d for d,q in enumerate(vmaxQ))
 z=(ws[:,0]==1).astype(np.int64);Q=14*np.bincount(flatM,weights=(z[:,None]*z[None,:]).ravel(),minlength=n).astype(np.int64)
 r=4*Q+d2;r[pd[3]]-=67*s[3];add_ub(r,0)
 r=11*Q-5*d2;r[pd[3]]-=68*s[3];add_ub(r,0)
 for k in range(7):
  r=-Q.copy();r[pd[3]]+=(2*k+1)*3*s[3];add_ub(r,14*k*(k+1))
 print('signed Q exact profile envelopes',vminQ,vmaxQ,flush=True)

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
objective=d2.copy().astype(float);objective[pd[3]]-=15*s[3]
for step in range(200):
 AE=np.array(eq);BE=np.array(be);AU=np.array(ub);BU=np.array(bu)
 es=np.maximum(1,np.maximum(np.abs(AE).max(1),np.abs(BE))).astype(float)
 us=np.maximum(1,np.maximum(np.abs(AU).max(1),np.abs(BU))).astype(float)
 res=linprog(objective,A_eq=AE/es[:,None],b_eq=BE/es,A_ub=AU/us[:,None],b_ub=BU/us,bounds=bounds,method='highs',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
 if not res.success:
  print('LP status',res.status,res.message,'step',step,'sec',time.monotonic()-t0,flush=True)
  np.savez('/tmp/a373-root-psd-rootcount-infeasible-data.npz',eq=np.array(eq),be=np.array(be),ub=np.array(ub),bu=np.array(bu),bounds=np.array(bounds),keys=keys)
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
    if float(r@v)/max(1,int(np.max(np.abs(r))))>1e-12:candidates.append((float(z),k,typ,x,r,int(g)))
 for z,k,typ,x,r,g in sorted(candidates,key=lambda z:z[0])[:40]:
  before=len(ub);add_ub(r,0)
  if len(ub)>before:new+=1;cuts.append(dict(block=k,kind=typ,x=x.tolist(),g=g,eigen=z,coeff=r.tolist()))
 print('step',step,'min eig',mins,'new',new,'ub',len(ub),'max-root count lower float',100*float(objective@v)/16,'sec',round(time.monotonic()-t0,3),flush=True)
 if step%10==0 or not new:
  # Exact weak-dual bound from rational rounded multipliers. Cancel
  # all residual coefficients by minimizing them over exact variable bounds.
  from fractions import Fraction
  S=10**18
  y=[round(float(x)*S/z) for x,z in zip(res.eqlin.marginals,es)]
  u=[min(0,round(float(x)*S/z)) for x,z in zip(res.ineqlin.marginals,us)]
  coeff=[sum(t*int(a[j]) for t,a in zip(y,AE))+sum(t*int(a[j]) for t,a in zip(u,AU)) for j in range(n)]
  cb=sum(t*int(b) for t,b in zip(y,BE))+sum(t*int(b) for t,b in zip(u,BU))
  for j,(l,h) in enumerate(bounds):
   delta=int(objective[j])*S-coeff[j];cb+=delta*(l if delta>=0 else h)
  exact=Fraction(cb,S)*100/16
  print('EXACT degree16 root count lower',str(exact),float(exact),flush=True)
  json.dump(dict(scale=S,y=y,u=u,exact_maxroots=str(exact),step=step),open('/tmp/a373-root-psd-rootcount-dual.json','w'))
  json.dump(cuts,open('/tmp/a373-root-psd-rootcount-cuts.json','w'))
  np.savez('/tmp/a373-root-psd-rootcount-lp.npz',eq=np.array(eq),be=np.array(be),ub=np.array(ub),bu=np.array(bu),bounds=np.array(bounds),keys=keys,objective=objective)
 if not new:print('NO NEW CUTS, NOT a certified feasible code',flush=True);break
json.dump(cuts,open('/tmp/a373-root-psd-rootcount-cuts.json','w'))
