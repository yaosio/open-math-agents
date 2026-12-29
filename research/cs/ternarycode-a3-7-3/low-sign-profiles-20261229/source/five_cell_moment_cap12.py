"""Conditional all-2-coordinate-cell<=12 aggregate 5D moment relaxation.
Requires the previously enumerated Lyons typed pair histogram file.
Exact dual evaluated in integers after mass-row rounding correction.
Assumptions: full size100 and d3; cell cap12; attributed Lyons frequency
30..37 and mixed N(2,5,3)<=52 cuts. No full-triple or degree assumption.
"""
import numpy as np,itertools,math,json,collections
from scipy.optimize import linprog
from fractions import Fraction
C=lambda n,k:math.comb(n,k) if 0<=k<=n else 0
K=lambda n,k,d:sum((-1)**i*2**(k-i)*C(d,i)*C(n-d,k-i) for i in range(k+1))
profiles=[]
for m in range(13):
 s=C(m,2);rows=[];rhs=[]
 for k in range(1,6):
  rows.append([2*K(5,k,d) for d in (3,4,5)]);rhs.append(-m*K(5,k,0)+(m%3!=0)*K(5,k,0))
  p=3**k;u,r=divmod(m,p);L=p*((p-r)*u*u+r*(u+1)**2)-m*m
  v=lambda d:sum(C(5-j,k-j)*K(5,j,d) for j in range(1,k+1))
  rows.append([2*v(d) for d in (3,4,5)]);rhs.append(C(5,k)*L-m*v(0))
 X=np.array([(a,b,s-a-b) for a in range(s+1) for b in range(s-a+1)]);ok=np.all(X@np.array(rows).T>=rhs,axis=1);profiles.extend((m,*e) for e in X[ok])
R=json.load(open('/tmp/a373-lyons-pair-histograms.json'));H=np.array(R['histograms']);H=H[H[:,2:].max(1)<=12];T=collections.Counter(map(tuple,H[:,:2]));combos=[q for q in itertools.combinations_with_replacement(range(10),7) if all(T[p] for p in itertools.combinations(q,2))];P=np.array(profiles);n=5+len(combos)+len(H)+len(P);i0=5;i1=i0+len(combos);i2=i1+len(H);A=[];B=[];U=[];V=[]
def eq(a,b):A.append(a);B.append(b)
def le(a,b):U.append(a);V.append(b)
def row():return np.zeros(n,dtype=np.int64)
for u,v,b in [(0,i0,4950),(i0,i1,1),(i1,i2,21),(i2,n,189)]:
 r=row();r[u:v]=1;eq(r,b)
for typ in T:
 r=row();r[i0:i1]=[-collections.Counter(itertools.combinations(q,2))[typ] for q in combos];r[i1:i2]=np.all(H[:,:2]==typ,axis=1);eq(r,0)
for m in range(13):
 r=row();r[i1:i2]=-np.count_nonzero(H[:,2:]==m,axis=1);r[i2:]=(P[:,0]==m);eq(r,0)
for j,d in enumerate((3,4,5),1):
 r=row();r[d-3]=-C(7-d,2);r[i2:]=P[:,j];eq(r,0)
r=row();r[:5]=[-C(7-d,1) for d in range(3,8)];r[i0:i1]=[sum(sum(C(a,2) for a in R['types'][i]) for i in q) for q in combos];eq(r,0)
r=row();r[:5]=[-C(7-d,2) for d in range(3,8)];r[i1:i2]=np.sum(H[:,2:]*(H[:,2:]-1)//2,axis=1);eq(r,0)
for k in range(1,8):
 r=row();r[:5]=[-2*K(7,k,d) for d in range(3,8)];le(r,99*K(7,k,0))
for k in range(1,8):
 p=3**k;u,s=divmod(100,p);L=p*((p-s)*u*u+s*(u+1)**2)-10000
 v=lambda d:sum(C(7-j,k-j)*K(7,j,d) for j in range(1,k+1))
 r=row();r[:5]=[-2*v(d) for d in range(3,8)];le(r,100*v(0)-C(7,k)*L)
r=row();r[0]=-1;le(r,-769)
A=np.array(A);B=np.array(B);U=np.array(U);V=np.array(V)
for i,sign in [(0,1),(0,-1)]:
 c=row();c[i]=sign;res=linprog(c,A_eq=A,b_eq=B,A_ub=U,b_ub=V,bounds=(0,None),method='highs');assert res.success
 scale=10**9;y=np.rint(res.eqlin.marginals*scale).astype(np.int64);v=np.minimum(0,np.rint(res.ineqlin.marginals*scale)).astype(np.int64)
 for j,(l,h) in enumerate([(0,i0),(i0,i1),(i1,i2),(i2,n)]):
  d=max(0,int(np.max((y@A+v@U-c*scale)[l:h])));y[j]-=d
 assert np.all(y@A+v@U<=c*scale) and np.all(v<=0)
 lb=Fraction(int(y@B+v@V),scale)
 print('exact',i,sign,lb,float(lb),'E',res.x[:5]);print('dual',json.dumps(dict(y=y.tolist(),v=v.tolist(),scale=scale,objective=i,sign=sign,bound=str(lb))))
