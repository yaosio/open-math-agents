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
R=json.load(open('/tmp/a373-lyons-marginal-tables.json'))
M1=[sum(a*a for a in r) for r in R['types']]
for j,mn,mx in [(1,min(M1),max(M1)),(2,R['min'],R['max'])]:
 row=np.array([2*C(7-d,j) for d in E]);le(row,C(7,j)*(mx-100));le(-row,-C(7,j)*(mn-100))
AA=np.array(A,dtype=np.int64);BB=np.array(B,dtype=np.int64);UU=np.array(U,dtype=np.int64);VV=np.array(V,dtype=np.int64)
print('profiles',N,'equality rows',len(B),'inequalities',len(V),flush=True)

# No optimization: replay the integer duals against every retained profile.
for idx in range(5):
 for sgn in (1,-1):
  path=Path(f'../scratch-cache/hole-radial-new-dual-{"low" if "--low" in sys.argv else "all"}-{idx}-{sgn}.json')
  r=json.loads(path.read_text());y=np.array(r['y'],dtype=np.int64);v=np.array(r['v'],dtype=np.int64);scale=int(r['scale'])
  assert r['objective']==idx and r['sign']==sgn and np.all(v<=0)
  # Prove every integer dot product fits signed int64.
  cap=sum(abs(int(a))*int(np.max(np.abs(row))) for a,row in zip(y,AA))+sum(abs(int(a))*int(np.max(np.abs(row))) for a,row in zip(v,UU))
  assert cap<2**63
  coeff=y@AA+v@UU;target=np.zeros(5+N,dtype=np.int64);target[idx]=scale*sgn;assert np.all(coeff<=target)
  value=sum(int(a)*int(b) for a,b in zip(y,BB))+sum(int(a)*int(b) for a,b in zip(v,VV))
  bound=Fraction(value,scale);assert bound==Fraction(r['bound'])
  print('VERIFIED',E[idx],sgn,bound,float(bound),'overflow cap',cap)
