"""Projected integer radial profile moment relaxation; numerical diagnostic,
with exact rational dual validation via category-mass shifts."""
from itertools import product,combinations_with_replacement
from math import comb
from fractions import Fraction
import numpy as np,sys,time,json
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from pathlib import Path
F=np.array(list(product(range(3),repeat=7)));s=np.array([comb(7,i)*2**i for i in range(8)],dtype=np.int64)
P=np.loadtxt('/tmp/a373-hole-local-projected-profiles-small.txt',dtype=np.int64);cat=P[:,0];D=P[:,1:];I=[2,3,7];N=len(P);E=list(range(3,8));m=100
A=[];B=[];U=[];V=[]
def eq(x,y,b):A.append(np.r_[x,y]);B.append(b)
def le(x,b):U.append(np.r_[x,np.zeros(N,dtype=np.int64)]);V.append(b)
z=np.zeros(5,dtype=np.int64)
for c,n in enumerate((100,1400,687)):eq(z,(cat==c).astype(np.int64),n)
eq(np.ones(5,dtype=np.int64),np.zeros(N,dtype=np.int64),4950)
def ballcount(i,k):return (i+1 if k==i else 0)+(2*(8-i) if k==i-1 else 0)+(i+1 if k==i+1 else 0)
for j,i in enumerate(I):
 eq(np.array([-2*int(k==i) for k in E]),D[:,j]*(cat==0),0)
 eq(np.array([-2*ballcount(i,k) for k in E]),D[:,j]*(cat<2),m*ballcount(i,0))
 eq(z,D[:,j],m*s[i])
wt=np.count_nonzero(F,axis=1)
for a,b in combinations_with_replacement(range(len(I)),2):
 i,j=I[a],I[b];pp=[]
 for k in range(8):
  w=np.array([1]*k+[0]*(7-k));pp.append(np.count_nonzero((wt==i)&(np.count_nonzero(F!=w,axis=1)==j)))
 eq(np.array([-2*pp[k] for k in E]),D[:,a]*D[:,b],m*pp[0])
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
for k in range(1,8):le(np.array([-2*K(k,i) for i in E]),m*K(k,0))
# Global lower bound previously independently established.
le(np.array([-1,0,0,0,0]),-769)
AA=np.array(A,dtype=np.int64);BB=np.array(B,dtype=np.int64);UU=np.array(U,dtype=np.int64);VV=np.array(V,dtype=np.int64)
print('profiles',N,'equality rows',len(B),'inequalities',len(V),flush=True)
t=time.monotonic();a=csr_matrix(AA);u=csr_matrix(UU)
for idx,sgn in [(0,1),(0,-1),(4,1),(4,-1)]:
 c=np.zeros(5+N);c[idx]=sgn
 r=linprog(c,A_ub=u,b_ub=VV,A_eq=a,b_eq=BB,bounds=(0,None),method='highs-ipm',options={'time_limit':60})
 print('objective',E[idx],sgn,'status',r.status,'value',r.fun,'E',None if not r.success else r.x[:5],'elapsed',time.monotonic()-t,flush=True)
 if not r.success:continue
 # Rational feasible dual: shift the 3 mass-row multipliers down enough
 # to cover any profile-column rounding error; adjust pair-total multiplier
 # to cover all 5 E-column errors.
 scale=10**8;y=np.rint(r.eqlin.marginals*scale).astype(np.int64);v=np.minimum(0,np.rint(r.ineqlin.marginals*scale)).astype(np.int64)
 coeff=y@AA+v@UU
 shifts=[]
 for k in range(3):
  delta=max(0,int(np.max(coeff[5:][cat==k])));y[k]-=delta;shifts.append(delta)
 delta=max(0,int(np.max(coeff[:5]-np.rint(c[:5]*scale).astype(np.int64))));y[3]-=delta
 coeff=y@AA+v@UU;assert np.all(coeff<=c*scale)
 lb=Fraction(int(y@BB+v@VV),scale);print('exact objective lower',str(lb),float(lb),'shifts',shifts,delta,flush=True)
 Path(f'/tmp/a373-hole-profile-small-dual-{idx}-{sgn}.json').write_text(json.dumps(dict(y=y.tolist(),v=v.tolist(),scale=scale,objective=idx,sign=sgn,bound=str(lb))))
