"""Global supporting inequalities for triple occupancy third/fourth moments.
At R=B3-4830>=6, outlier histogram counts h_0,h_1,h_2,h_5,...,h_8 are
nonnegative integers, at least two high. Remaining h_3,h_4 fixed by total
cell count and mass. Construct exact affine bounds valid for EVERY R>=6,
tight at R=6, via tiny knapsack and a proven all-larger-R envelope.
This is an aggregate integer hull, not search over code realizations.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb,gcd
from pathlib import Path
import numpy as np,sys
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];assert M==100
cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v)
types=(0,1,2,5,6,7,8);cost=[(t-3)*(t-4)//2 for t in types]
def G(t,j):return comb(t,j) if t>=j else 0
def coeff(t,j):return G(t,j)+(t-4)*G(3,j)+(3-t)*G(4,j)
base=[280*G(3,j)+665*G(4,j) for j in (3,4)]
hs=[]
def dfs(i,left,a):
 if i==len(types):
  if left==0 and sum(a[3:])>=2:hs.append(a)
  return
 for u in range(left//cost[i]+1):dfs(i+1,left-u*cost[i],a+(u,))
dfs(0,6,())
points=sorted(set(tuple(base[j]+sum(n*coeff(t,j+3) for n,t in zip(h,types)) for j in (0,1)) for h in hs))
def cross(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def half(P):
 s=[]
 for x in P:
  while len(s)>1 and cross(s[-2],s[-1],x)<=0:s.pop()
  s.append(x)
 return s
hull=half(points)[:-1]+half(points[::-1])[:-1];assert len(hull)>=3
print('R6 aggregate occupancy signatures',len(hs),'distinct A3,A4',len(points),'hull',hull,flush=True)
# T3 and T4 aggregate triple-cell binomial moments.
A3=np.zeros(nv,dtype=object);A4=A3.copy();R=A3.copy();C=A3.copy();C[0]=1;R[0]=-4830
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split())
 if k not in (2,3,4):continue
 W=np.array(rest[comb(k,2):]).reshape(k,7);mono=sum(len(set(W[:,j]))==1 for j in range(7));val=amb*(comb(mono,3) if mono>=3 else 0)
 if k==2:R[i]=val
 elif k==3:A3[i]=val
 else:A4[i]=val
rows=[]
for x,y in zip(hull,hull[1:]+hull[:1]):
 # CCW hull: interior left of edge, outward normal (dy,-dx).
 a=y[1]-x[1];b=x[0]-y[0];g=gcd(abs(a),abs(b));a//=g;b//=g
 G6=max(a*u+b*w for u,w in points);assert G6==a*x[0]+b*x[1]
 G0=a*base[0]+b*base[1];c=[a*coeff(t,3)+b*coeff(t,4) for t in types]
 # DP over costs and high-cell count capped at2.
 B=100;dp=[[None]*3 for _ in range(B+1)];dp[0][0]=0
 for r in range(B+1):
  for h in range(3):
   if dp[r][h] is None:continue
   for t,f,z in zip(types,cost,c):
    if r+f>B:continue
    k=min(2,h+(t>=5));new=dp[r][h]+z
    if dp[r+f][k] is None or new>dp[r+f][k]:dp[r+f][k]=new
 assert G0+dp[6][2]==G6
 a0=max(Q(z,f) for z,f in zip(c,cost))
 assert Q(G6)<=G0+6*a0
 # For any R>=B, G<=G0+a0 R; its slope from (6,G6)
 # decreases with R. The tail slope at B suffices.
 alpha=max([Q(G0+dp[r][2]-G6,r-6) for r in range(7,B) if dp[r][2] is not None]+[(G0+a0*B-G6)/Q(B-6)])
 beta=Q(G6)-6*alpha
 den=alpha.denominator;num=alpha.numerator;assert beta*den==int(beta*den)
 row=den*(a*A3+b*A4)-num*R-int(beta*den)*C
 g=0
 for z in row:g=gcd(g,int(z))
 row=np.array([int(z)//max(1,g) for z in row],np.int64);rows.append(row)
 print('global inequality',a,b,'A3,A4 <=',alpha,'R +',beta,'violation',float(row@v),flush=True)
P=np.array(rows,np.int64);save_npz(str(prefix)+'-r-integer-hull-cuts.npz',csr_matrix(P));print('RESULT',P.shape,'violated',int(np.sum(P@v>1e-7)),flush=True)
