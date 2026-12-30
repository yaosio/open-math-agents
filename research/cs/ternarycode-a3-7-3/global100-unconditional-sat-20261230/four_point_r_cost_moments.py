"""Global degree-four constraints for R=B3-4830 in a 100-word code.
Uses independently reproduced Astra crossing result, no9 and exact R>=6.
No case enumeration of whole codes.
"""
import numpy as np,sys
from itertools import product
from math import comb,gcd
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];assert M==100
cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v)
B=np.zeros(nv,dtype=object);BB=B.copy();axis2=B.copy();proj2=B.copy();ff=B.copy();const=B.copy();const[0]=1
cost=lambda t:(t-3)*(t-4)//2
a=[cost(j)**2 for j in range(5)];co=[]
for _ in range(5):co.append(a[0]);a=[a[j+1]-a[j] for j in range(len(a)-1)]
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split());pairs=[(a,b) for a in range(k) for b in range(a)];ds=rest[:len(pairs)];W=np.array(rest[len(pairs):]).reshape(k,7)
 if k==0:ff[i]=945*co[0]
 else:
  mono=sum(len(set(W[:,j]))==1 for j in range(7))
  ff[i]=amb*(comb(mono,3) if mono>=3 else 0)*co[k]
 if k<2:continue
 f=[comb(7-d,3) if 7-d>=3 else 0 for d in ds]
 g=[(W[x]==W[y]).astype(np.int64)*(comb(6-d,2) if 6-d>=2 else 0) for (x,y),d in zip(pairs,ds)]
 if k==2:B[i]=amb*f[0]
 for (p1,u,x),(p2,w,y) in product(zip(pairs,f,g),repeat=2):
  if len(set(p1+p2))==k:
   BB[i]+=amb*u*w;axis2[i]+=amb*int(x@y)
   a,b=p1;c,d=p2;mono=int(np.sum((W[a]==W[b])&(W[c]==W[d])))
   proj2[i]+=amb*(comb(mono,3) if mono>=3 else 0)
# Independent exact check against a known 99-word code. Algebraic moment
# identities hold for any size; the structural cost bounds below use 100.
from fractions import Fraction
q=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());q.append(Fraction(2187*n,99*a))
w=list(map(int,open('/tmp/a373-switched-99-codes.txt').readlines()[1].split()));F=[]
for x in w:
 t=[]
 for j in range(7):t.append(x%3);x//=3
 F.append(t[::-1])
F=np.array(F);bs=0;ax=np.zeros(7,np.int64);f2=0
from itertools import combinations
for I in combinations(range(7),3):
 cnt=np.bincount(F[:,I]@np.array([9,3,1]),minlength=27)
 b=sum(comb(int(t),2) for t in cnt);bs+=b;ax[list(I)]+=b;f2+=sum(cost(int(t))**2 for t in cnt)
assert sum(int(a)*z for a,z in zip(B,q))==Fraction(2187*bs,99)
assert sum(int(a)*z for a,z in zip(BB,q))==Fraction(2187*bs**2,99)
assert sum(int(a)*z for a,z in zip(axis2,q))==Fraction(2187*int(ax@ax),99)
assert sum(int(a)*z for a,z in zip(ff,q))==Fraction(2187*f2,99)
print('exact real99 check PASS',bs,int(ax@ax),f2,flush=True)
R=B-4830*const;RR=BB-9660*B+4830**2*const
# r_i=cost sum over triples through i: sum_i B_i=3B3.
A2=axis2-6*2070*B+7*2070**2*const
P2=proj2-276*B+35*138**2*const
# For any t=0..8, f=(t-3)(t-4)/2 ∈ {0,1,3,6,10}, R=sum f.
# At least two positive-cost cells (Astra crossing). Exhaust tiny cost
# sums 6..10; for R>=11 use sum f^2<=10R<=19R-96.
def maxsq(s):
 if s==0:return 0
 dp=[-1]*(s+1);dp[0]=0
 for x in range(1,s+1):
  dp[x]=max([dp[x-f]+f*f for f in (1,3,6,10) if f<=x and dp[x-f]>=0],default=-1)
 return max((f*f+dp[s-f] for f in (1,3,6,10) if f<s and dp[s-f]>=0),default=-1)
assert [maxsq(s) for s in range(6,11)]==[18,37,38,45,46]
assert all(maxsq(s)<=19*s-96 for s in range(6,11))
# At least 6 axes have r_i>=1, 0<=r_i<=R, sum r_i=3R.
# The maximal squared sum for R>=6 occurs at R,R,R-3,1,1,1,0.
# Exact moment inequalities:
rows=[];labels=[]
def add(r,label):
 g=0
 for z in r:g=gcd(g,int(z))
 if not g:return
 r=np.array([int(z)//g for z in r],np.int64);rows.append(r);labels.append(label)
add(ff-19*R+96*const,'cost square vs R, high-triple coverage')
add(ff-10*R,'cost square bound')
add(R-ff,'integer-positive cost square lower')
add(A2-3*RR+6*R-12*const,'axis cost square upper, six active axes')
add(9*RR-7*A2,'axis square Cauchy')
# At least two distinct triple projections contain high cells.
# Thus >=2 nonzero projection-cost integers, sum R.
add(P2-RR+2*R-2*const,'triple projection cost square upper')
add(R-P2,'triple projection cost square lower')
add(3*P2-A2,'projection vs axis squares lower')
add(A2-P2-2*RR,'projection vs axis squares upper')
# R<=7140 from 35 triple tables, each 100 words with cell cap8:
# max pair sum per table = 12*28+6=342, B3<=11970.
add(RR-(7140+6)*R+7140*6*const,'R support square')
# Each r_i integer, sum_i r_i=3R.
for k in range(30):add((2*k+1)*3*R-A2-7*k*(k+1)*const,f'axis integer moment {k}')
# R integer as well.
for k in range(6,31):add((2*k+1)*R-RR-k*(k+1)*const,f'R integer moment {k}')
P=np.array(rows,np.int64);values=P@v
print('R mean',float((R@v)/(2187/100)),'R2 mean',float((RR@v)/(2187/100)),'axis sq mean',float((A2@v)/(2187/100)),'cost sq mean',float((ff@v)/(2187/100)),flush=True)
for l,z in zip(labels,values):
 if z>1e-7:print('violated',l,float(z),flush=True)
save_npz(str(prefix)+'-r-cost-cuts.npz',csr_matrix(P));print('RESULT',P.shape,'violated',int(np.sum(values>1e-7)),flush=True)
