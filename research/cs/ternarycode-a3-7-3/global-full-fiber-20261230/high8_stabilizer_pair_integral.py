"""Conditional two-word moment relaxation with all eight mandatory anchor words.
Anchor normalized to prefix000, perfect ternary [4,2,3] tail less its zero.
Use full anchor stabilizer and exact integer matrix; floating solve is discovery.
No Lyons bound. Every actual size100 H8 code has feasible averaged moments.
"""
import itertools as it, numpy as np, collections as C, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from math import comb
from fractions import Fraction
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int16);pw=3**np.arange(6,-1,-1);P={(a,b,(a+b)%3,(a+2*b)%3) for a,b in it.product(range(3),repeat=2)}
anc=np.array([(0,0,0)+w for w in sorted(P-{(0,)*4})]);ad=anc@pw;D=np.count_nonzero(W[:,None]!=anc[None,:],axis=2);allowed=(D>=3).all(axis=1)|(D==0).any(axis=1);ids=np.flatnonzero(allowed);V=W[ids];n=len(V);rev=np.full(2187,-1,dtype=np.int32);rev[ids]=np.arange(n);anchor=set(rev[ad]);d=np.count_nonzero(V[:,None]!=V[None,:],axis=2)
pre=list(it.product(it.permutations(range(3)),it.product((1,2),repeat=3)));tail=[]
for p in it.permutations(range(4)):
 for s in it.product((1,2),repeat=4):
  if {tuple(s[j]*w[p[j]]%3 for j in range(4)) for w in P}==P:tail.append((p,s))
assert len(pre)==len(tail)==48
maps=[]
for p,s in pre:
 for q,t in tail:
  ix=rev[((V[:,list(p)+[3+j for j in q]]*np.array(s+t))%3)@pw];assert min(ix)>=0;maps.append(ix)
G=np.array(maps,dtype=np.int16);assert G.shape==(2304,n)
orb=np.full(n,-1,dtype=np.int32);reps=[]
for v in range(n):
 if orb[v]>=0:continue
 orb[G[:,v]]=len(reps);reps.append(v)
nx=len(reps);M=np.full((n,n),-1,dtype=np.int32);ny=nx
for a in reps:
 stab=G[G[:,a]==a];r=np.full(n,-1,dtype=np.int32);r[a]=orb[a]
 for b in range(n):
  if r[b]>=0 or d[a,b]<3:continue
  bset=stab[:,b]
  v=ny;ny+=1
  r[bset]=v
 for aa in np.flatnonzero(orb==orb[a]):
  g=G[np.flatnonzero(G[:,a]==aa)[0]]
  valid=r>=0
  M[aa,g[valid]]=r[valid]
assert np.all((M>=0)==((d>=3)|(d==0)))
parent=list(range(ny))
def find(i):
 while parent[i]!=i:
  parent[i]=parent[parent[i]];i=parent[i]
 return i
valid=M>=0
for a,b in np.unique(np.stack([M[valid],M.T[valid]],axis=1),axis=0):
 a,b=find(int(a)),find(int(b))
 if a!=b:parent[max(a,b)]=min(a,b)
roots=[find(i) for i in range(ny)];index={r:i for i,r in enumerate(sorted(set(roots)))}
mapping=np.array([index[r] for r in roots]);M[valid]=mapping[M[valid]];ny=len(index)
assert list(mapping[:nx])==list(range(nx)) and np.array_equal(M,M.T)
print('candidate count',n,'one-point orbits',nx,'total variables',ny,'group',len(G),flush=True)
# Tight anchors: pair involving any fixed anchor equals other singleton.
# All LP rows integer; duplicate rows deduplicated.
eq={};ub={}
def add(R,rhs,E=False):
 q=tuple(sorted((int(i),int(v)) for i,v in R.items() if i>=0 and v))
 A=eq if E else ub
 if q in A:
  if E:assert A[q]==rhs
  else:A[q]=min(A[q],rhs)
 else:A[q]=rhs
def row(v,rhs,x=None,coef=0,E=False):
 c=C.Counter(int(j) for j in v if j>=0)
 if x is not None:c[x]+=coef
 add(c,rhs,E)
def single(i):return int(orb[i])
def pair(i,j):return int(M[i,j])
for i in anchor:add({single(i):1},1,True)
for a in reps:
 x=single(a);c=C.Counter(M[a,M[a]>=0]);c[x]-=100;add(c,0,True)
 for b in range(n):
  y=pair(a,b)
  if y<0:continue
  z=single(b)
  if a in anchor and y!=z:add({y:1,z:-1},0,True)
  if b in anchor and y!=x:add({y:1,x:-1},0,True)
  if y!=x:add({y:1,x:-1},0)
  if y!=z:add({y:1,z:-1},0)
  # Frechet lower; coefficients may share singleton orbit.
  if y!=x and y!=z:
   c=C.Counter([x,z]);c[y]-=1;add(c,1)
# Candidate masks for ordinary and conditioned necessary box constraints.
B=[]
def box(mask,cap):
 a=np.flatnonzero(mask)
 if len(a)>cap:B.append((a,cap))
for w in W:box(np.count_nonzero(V!=w,axis=1)<=1,1)
for k,cap in [(1,38),(2,18),(3,8),(4,3)]:
 for I in it.combinations(range(7),k):
  for t in it.product(range(3),repeat=k):
   mask=(V[:,I]==t).all(axis=1);box(mask,cap)
   if k==1:box(~mask,74)
for I in it.combinations(range(7),2):
 for t in it.product(range(3),repeat=2):box((V[:,I]!=t).all(axis=1),54)
for I in it.combinations(range(7),3):
 for t in it.product(range(3),repeat=3):box((V[:,I]!=t).all(axis=1),42)
 for j in range(3):
  for t in it.product(range(3),repeat=3):
   mask=(V[:,I[j]]==t[j]);others=[k for k in range(3) if k!=j]
   for k in others:mask&=V[:,I[k]]!=t[k]
   box(mask,22)
# Extra verified high anchor cages for each section, face and cube through anchor.
for j in range(3):box(V[:,j]==0,34)
for j in range(3):
 for a,b in it.product((1,2),repeat=2):
  q=[k for k in range(3) if k!=j]
  box((V[:,j]==0)&(V[:,q[0]]!=a)&(V[:,q[1]]!=b),18)
for a in it.product((1,2),repeat=3):box((V[:,:3]!=a).all(axis=1),37)
print('boxes',len(B),flush=True)
row(orb,100,E=True)
for q,u in B:row(orb[q],u)
for a in reps:
 x=single(a)
 for q,u in B:row(M[a,q],0,x,-u)
# Delsarte energy global.
def K(k,j):
 return sum((-1)**i*2**(k-i)*comb(j,i)*comb(7-j,k-i) for i in range(k+1) if i<=j and k-i<=7-j)
for k in range(1,8):
 c=C.Counter()
 for a in reps:
  wt=int((orb==orb[a]).sum());q=M[a];valid=q>=0
  for b in np.flatnonzero(valid):c[q[b]]-=wt*K(k,int(d[a,b]))
 add(c,0)
# Global B3 >=4836, derived independently via exact low-R exclusion.
c=C.Counter()
for a in reps:
 wt=int((orb==orb[a]).sum())
 for b in np.flatnonzero(M[a]>=0):
  j=int(d[a,b])
  if j in (3,4):c[M[a,b]]-=wt*(4 if j==3 else 1)
add(c,-2*4836)
# Integer convexity of each coordinate-cell load: for integer t>=0,
# t(t-1) >= 2s t - s(s+1). Conditional moments already bound above.
for k,cap in [(1,38),(2,18),(3,8),(4,3)]:
 for I in it.combinations(range(7),k):
  for t in it.product(range(3),repeat=k):
   q=np.flatnonzero((V[:,I]==t).all(axis=1));z=C.Counter(orb[q]);p=C.Counter(M[np.ix_(q,q)].ravel());p.pop(-1,None)
   for a,v in z.items():p[a]-=v
   # Focus k<=4 with useful s near average, and all s for small cells.
   S=range(cap) if k>=2 else range(26,38)
   for h in S:
    c=C.Counter({a:-v for a,v in p.items()})
    for a,v in z.items():c[a]+=2*h*v
    add(c,h*(h+1))
# For an actual code, each orbit occupancy is an integer. Exact discrete
# moment curvature applies to any union of point orbits as well as a cell.
# These particular groups use prefix weight, tail distance to the perfect
# code/missing center, and the fifteen point orbits.
groups=[np.flatnonzero(orb==i) for i in range(nx)]
for a in range(4):groups.append(np.flatnonzero(np.count_nonzero(V[:,:3],axis=1)==a))
for a in range(5):groups.append(np.flatnonzero(np.count_nonzero(V[:,3:],axis=1)==a))
for a,b in it.combinations(range(nx),2):groups.append(np.flatnonzero((orb==a)|(orb==b)))
for q in groups:
 z=C.Counter(orb[q]);p=C.Counter(M[np.ix_(q,q)].ravel());p.pop(-1,None)
 for a,v in z.items():p[a]-=v
 for h in range(min(len(q),100)):
  c=C.Counter({a:-v for a,v in p.items()})
  for a,v in z.items():c[a]+=2*h*v
  add(c,h*(h+1))
# Singleton x along conditional marginals degree constraint mean etc can be added.
print('rows',len(ub),len(eq),flush=True)
def matrix(A):
 ii=[];jj=[];vv=[]
 for i,q in enumerate(A):
  for j,v in q:ii.append(i);jj.append(j);vv.append(v)
 return csr_matrix((vv,(ii,jj)),shape=(len(A),ny))
from scipy.linalg import eigh
valid=M>=0;labels=M[valid];outer_i,outer_j=np.nonzero(valid)
for iteration in range(4):
 r=linprog(np.zeros(ny),A_ub=matrix(ub),b_ub=list(ub.values()),A_eq=matrix(eq),b_eq=list(eq.values()),bounds=(0,1),method="highs-ipm",options={"time_limit":90})
 print("iteration",iteration,"status",r.status,r.message,"rows",len(ub),flush=True)
 if not r.success:break
 Y=np.zeros((n,n));Y[valid]=r.x[labels];x=r.x[orb]
 Z=Y-np.outer(x,x)
 es,vs=eigh(Z,subset_by_index=(0,25),driver="evr")
 print("minimum covariance eigenvalues",es[:8],flush=True)
 if es[0]>=-1e-7:break
 n0=len(ub)
 # PSD of moment matrix [1,x';x,Y], exact integer rounded vector.
 for j,e in enumerate(es):
  if e>=-1e-7:continue
  f=np.rint(vs[:,j]*10000).astype(np.int64);a0=int(round(-f@x))
  v=np.zeros(ny,np.int64);np.add.at(v,labels,f[outer_i]*f[outer_j])
  if a0:np.add.at(v,orb,2*a0*f)
  if -v@r.x>a0*a0+1e-5:add({i:-int(c) for i,c in enumerate(v) if c},a0*a0)
 print("new PSD cuts",len(ub)-n0,flush=True)
 if len(ub)==n0:break
np.savez("/tmp/a373-high8-pair-orbits.npz",M=M,orb=orb,ids=ids,solution=(r.x if r.success else np.array([])))

# Exact integer orbit-count rescaling: actual selected unordered pairs in
# each non-diagonal orbit and point counts in each singleton orbit.
# Pair orbit sizes count directed pairs, so divide by 2 except diagonal.
wt=np.bincount(labels,minlength=ny)
assert np.all(wt[nx:]%2==0)
wt[nx:]//=2
assert all(wt[i]==np.count_nonzero(orb==i) for i in range(nx))
A=matrix(ub);E=matrix(eq)
from scipy.sparse import save_npz
save_npz("/tmp/a373-high8-integral-ub.npz",A)
save_npz("/tmp/a373-high8-integral-eq.npz",E)
np.savez("/tmp/a373-high8-integral-bounds.npz",wt=wt,ub=np.array(list(ub.values())),eq=np.array(list(eq.values())),nx=nx,point_orbits=ids[reps])
print("integer orbit sizes",wt[:nx],"pair counts total",sum(wt[nx:]),flush=True)
