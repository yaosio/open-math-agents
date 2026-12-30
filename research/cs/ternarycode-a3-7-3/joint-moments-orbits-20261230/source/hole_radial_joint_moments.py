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
P=np.loadtxt('/tmp/a373-hole-local-projected-profiles.txt',dtype=np.int64);P=P[(P[:,0]==0)|((P[:,0]==1)&(3*P[:,2]+2*P[:,1]<=66))|((P[:,0]==2)&(3*P[:,2]+4*P[:,1]<=84))];cat=P[:,0];D=P[:,1:];I=[2,3,6,7];N=len(P);E=list(range(3,8));m=100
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
le(np.array([-1,0,0,0,0]),-775)
le(np.array([1,0,0,0,0]),1238)
if "--low" in sys.argv:le(np.array([1,0,0,0,0]),800)
AA=np.array(A,dtype=np.int64);BB=np.array(B,dtype=np.int64);UU=np.array(U,dtype=np.int64);VV=np.array(V,dtype=np.int64)
print('profiles',N,'equality rows',len(B),'inequalities',len(V),flush=True)

# Column generation: exact same LP relaxation; dense constraint matrix is
# small in rows, price all columns via vectorized dual dot products.
rng=np.random.default_rng(20261229);S=set(range(5))|set((5+rng.choice(N,200,replace=False)).tolist());t=time.monotonic();nrow=len(B);ART=np.column_stack((np.eye(nrow),-np.eye(nrow)))
from itertools import combinations
directions=[]
for i,j in combinations(range(5),2):
 for x,y in product((1,-1),repeat=2):
  direction=np.zeros(5,dtype=np.int64);direction[i]=x;direction[j]=y;directions.append(direction)
for num,direction in enumerate(directions):
 idx=num;sgn=1;c=np.zeros(5+N);c[:5]=direction
 for step in range(150):
  J=np.array(sorted(S));A0=np.column_stack((AA[:,J],ART));U0=np.column_stack((UU[:,J],np.zeros((len(V),2*nrow))))
  rc=np.r_[c[J],np.full(2*nrow,1000.)]
  r=linprog(rc,A_ub=U0,b_ub=VV,A_eq=A0,b_eq=BB,bounds=(0,None),method='highs',options={'time_limit':10})
  if not r.success:print('LP fail',r.status,r.message);break
  red=c-r.eqlin.marginals@AA-r.ineqlin.marginals@UU;red[J]=0
  mn=red.min();arts=r.x[len(J):].sum()
  if step%5==0:print('objective',direction.tolist(),sgn,'step',step,'cols',len(J),'minred',mn,'art',arts,'elapsed',time.monotonic()-t,flush=True)
  if mn>=-1e-7:
   assert arts<1e-6
   scale=10**8;y=np.rint(r.eqlin.marginals*scale).astype(np.int64);v=np.minimum(0,np.rint(r.ineqlin.marginals*scale)).astype(np.int64)
   coeff=y@AA+v@UU;shifts=[]
   for k in range(3):
    delta=max(0,int(np.max(coeff[5:][cat==k])));y[k]-=delta;shifts.append(delta)
   delta=max(0,int(np.max(coeff[:5]-np.rint(c[:5]*scale).astype(np.int64))));y[3]-=delta
   coeff=y@AA+v@UU;assert np.all(coeff<=c*scale)
   lb=Fraction(int(y@BB+v@VV),scale);print('RESULT',direction.tolist(),sgn,'opt',r.fun,'exact',str(lb),float(lb),'cols',len(J),'elapsed',time.monotonic()-t,flush=True)
   Path(f'../scratch-cache/hole-radial-joint-dual-{"low" if "--low" in sys.argv else "all"}-{idx}-{sgn}.json').write_text(json.dumps(dict(y=y.tolist(),v=v.tolist(),scale=scale,direction=direction.tolist(),objective=idx,sign=sgn,bound=str(lb))))
   break
  add=np.argpartition(red,127)[:128];S.update(int(i) for i in add if red[i]<-1e-7)
 else:print('CAP',idx,sgn,flush=True)
