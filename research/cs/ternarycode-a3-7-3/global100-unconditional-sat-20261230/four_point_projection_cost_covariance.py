"""Degree-four moment matrix of all 35 triple-projection costs R_T.
Johnson symmetry gives only four distinct second moments by |T∩U|.
PSD, products of exact nonnegative projection/axis cost forms, and
integer rounding yield further unconditional global size100 inequalities.
"""
import numpy as np,sys,itertools
from pathlib import Path
from fractions import Fraction
from math import comb,gcd,lcm
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];assert M==100
cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}';nv=2249
v=np.load(str(prefix)+'-strong-candidate.npy')
TT=list(itertools.combinations(range(7),3));tm=np.array([sum(1<<j for j in t) for t in TT])
intersection=np.array([[(int(x&y)).bit_count() for y in tm] for x in tm],np.int8);cnt=np.bincount(intersection.ravel(),minlength=4)
B=np.zeros(nv,dtype=object);BB=np.zeros((4,nv),dtype=object);C=np.zeros(nv,dtype=object);C[0]=1
# For each pair of agreement-coordinate subsets A,B, count triple choices
# with a specified intersection. Exactly 128x128 masks, cached.
from functools import lru_cache
@lru_cache(None)
def count(x,y):
 a=np.flatnonzero((tm&x)==tm);b=np.flatnonzero((tm&y)==tm)
 return np.bincount(intersection[np.ix_(a,b)].ravel(),minlength=4)
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split());pairs=[(a,b) for a in range(k) for b in range(a)];W=np.array(rest[comb(k,2):]).reshape(k,7)
 if k<2:continue
 masks=[sum(1<<j for j in range(7) if W[a,j]==W[b,j]) for a,b in pairs]
 if k==2:
  z=int(masks[0]).bit_count();B[i]=amb*(comb(z,3) if z>=3 else 0)
 for (p,x),(q,y) in itertools.product(zip(pairs,masks),repeat=2):
  if len(set(p+q))==k:BB[:,i]+=amb*count(x,y)
# BB[s] is sum_T,U intersection s of E[B_T B_U] normalized.
# ∑ over T,U with fixed s of the cross linear term is 2*degree_s*B3.
R=B-4830*C
deg=cnt//35;assert np.all(cnt==deg*35)
RR=np.array([BB[s]-276*int(deg[s])*B+138**2*int(cnt[s])*C for s in range(4)],dtype=object)
# Independent exact check on real99: even with baseline138, algebra of
# projection cost matrix holds for any code size.
q=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());q.append(Fraction(2187*n,99*a))
w=list(map(int,open('/tmp/a373-switched-99-codes.txt').readlines()[1].split()));F=[]
for x in w:
 t=[]
 for j in range(7):t.append(x%3);x//=3
 F.append(t[::-1])
F=np.array(F);z=[]
for I in TT:
 c=np.bincount(F[:,I]@np.array([9,3,1]),minlength=27);z.append(sum(comb(int(n),2) for n in c)-138)
z=np.array(z,np.int64);P=z[:,None]*z[None,:]
assert all(sum(int(a)*b for a,b in zip(RR[s],q))==Fraction(2187*int(P[intersection==s].sum()),99) for s in range(4))
print('exact real99 projection cost moments PASS',flush=True)
moment=np.array([float(RR[s]@v)/cnt[s] for s in range(4)])
A=moment[intersection];base=float(v[0]);mu=float(R@v)/35;Qmat=np.empty((36,36));Qmat[0,0]=base;Qmat[0,1:]=Qmat[1:,0]=mu;Qmat[1:,1:]=A
# use common denominator exact rows for 1,R_T,R_T R_U averages.
den=lcm(35,*map(int,cnt));rows=[];seen=set()
def add(x,y):
 # x,y linear forms in coordinates [1,R_T...,R_U...] with exact integer coeffs.
 a=-int(x[0])*int(y[0])*den*C
 a-=int(x[0]*sum(y[1:])+y[0]*sum(x[1:]))*(den//35)*R
 z=x[1:,None]*y[None,1:];coef=np.bincount(intersection.ravel(),weights=z.ravel(),minlength=4).astype(np.int64)
 for s in range(4):a-=int(coef[s])*(den//int(cnt[s]))*RR[s]
 g=0
 for z in a:g=gcd(g,int(z))
 if not g:return
 a=np.array([int(z)//g for z in a],np.int64)
 if a.tobytes() not in seen:seen.add(a.tobytes());rows.append(a)
# PSD of full (1,R_T) vector.
scale=np.array([1]+[1/10]*35);ev,W=np.linalg.eigh(Qmat*scale[:,None]*scale[None,:])
print('projection cost min eigen',float(ev.min()),'raw intersection moment',moment.tolist(),flush=True)
for a,x in zip(ev,W.T):
 if a<-1e-8:
  y=x*scale;y=np.rint(y/np.max(np.abs(y))*1000).astype(np.int64);add(y,y)
# All forms are nonnegative on any actual size100 word code.
forms=[]
e0=np.r_[1,np.zeros(35,np.int64)]
Rform=np.r_[0,np.ones(35,np.int64)]
forms.extend([e0,Rform-6*e0,7140*e0-Rform])
for i in range(35):
 z=np.zeros(36,np.int64);z[i+1]=1;forms.extend([z,Rform-e0-z])
axes=[]
for a in range(7):axes.append(np.r_[0,np.array([a in j for j in TT],np.int64)])
for i,x in enumerate(axes):
 forms.extend([x,Rform-x])
 for y in axes[:i]:forms.append(x+y-e0)
F=np.array(forms);Z=F@Qmat@F.T;normal=1./np.sqrt(np.maximum(1,np.abs(np.diag(Z))));Z=Z*normal[:,None]*normal[None,:]
ids=np.argwhere(np.triu(Z)<-1e-8)
if len(ids):
 zz=Z[ids[:,0],ids[:,1]];_,ix=np.unique(np.round(zz,9),return_index=True)
 for i,j in ids[ix[:300]]:add(F[i],F[j])
# Each R_T, each r_i, each sum of two projection costs is integer.
forms=[Rform]+axes
for i in range(35):
 z=np.zeros(36,np.int64);z[i+1]=1;forms.append(z)
 for j in range(i):
  y=z.copy();y[j+1]=1;forms.append(y)
for x in forms:
 k=int(np.floor((x@Qmat[:,0])/base));a=x-k*e0;b=x-(k+1)*e0
 if a@Qmat@b<-1e-7:add(a,b)
# Abstract integer support hull: costs of total six distributed among
# 35 triples, covering at least six positions. For every integer R>=7,
# g.P <= max(g)*R^2. Thus each exact facet of R6 profiles extends
# globally as g.P <= G6 + alpha*(R^2-36), alpha=(49*gmax-G6)/13.
from scipy.spatial import ConvexHull
profile_path=Path('/tmp/a373-r6-abstract-projection-profiles.txt')
if profile_path.exists():
 profiles=np.loadtxt(profile_path,dtype=np.int64);assert np.all(profiles.sum(axis=1)==36)
 pts=profiles[:,:3];hull=ConvexHull(pts);norms=set()
 for face in hull.simplices:
  a,b,c=pts[face];g=np.cross(b-a,c-a);gg=max(1,int(np.gcd.reduce(np.abs(g))));g//=gg
  vals=pts@g
  if not np.all(vals<=a@g):g=-g;vals=-vals
  assert np.all(vals<=a@g)
  H=int(a@g);key=tuple(map(int,g))+(H,)
  if key in norms:continue
  norms.add(key);g=np.r_[g,0];gmax=int(g.max());alpha=Fraction(49*gmax-H,13)
  assert alpha>=gmax # tail ratio decreases, since H<=36*gmax
  beta=Fraction(H)-36*alpha;dd=alpha.denominator;nn=alpha.numerator
  row=dd*sum(int(g[i])*RR[i] for i in range(4))-nn*RR.sum(axis=0)-int(beta*dd)*C
  gg=0
  for z in row:gg=gcd(gg,int(z))
  row=np.array([int(z)//max(1,gg) for z in row],np.int64)
  if row.tobytes() not in seen:seen.add(row.tobytes());rows.append(row)
  print('global abstract projection hull',g.tolist(),'alpha',alpha,'beta',beta,'violation',float(row@v),flush=True)
 print('exact projection hull facets',len(norms),flush=True)
P=np.array(rows,np.int64).reshape(-1,nv);save_npz(str(prefix)+'-projection-cost-covariance.npz',csr_matrix(P))
print('RESULT',P.shape,'violated',int(np.sum(P@v>1e-7)),flush=True)
