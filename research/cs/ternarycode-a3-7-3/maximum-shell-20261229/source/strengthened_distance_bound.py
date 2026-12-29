"""Exact Fourier/integer marginal lower bound: E3 >=20762/27 for size100."""
from math import comb
from fractions import Fraction as Q
N=7;M=100
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(N-i,k-j) for j in range(k+1))
# Since M=1 mod3 each character sum has squared modulus >=1.
rows=[];rhs=[]
for k in range(1,8):
 rows.append([-K(k,i) for i in range(3,8)]);rhs.append(Q(M-1,2)*K(k,0))
# All 3-coordinate marginals: 27 cells sum100, minimum squares when 19 of4,8 of3.
d,r=divmod(M,27);L=27*((27-r)*d*d+r*(d+1)**2)-M*M
assert L==152
V=[sum(C(N-j,3-j)*K(j,i) for j in range(1,4)) for i in range(8)]
rows.append([-V[i] for i in range(3,8)]);rhs.append(Q(M*V[0]-C(N,3)*L,2))
y=[Q(0),-Q(1,81),-Q(8,1215),Q(0),Q(0),-Q(1,243),Q(0),-Q(4,405)];z=Q(70,243)
v=[z+sum(y[j]*rows[j][i] for j in range(8)) for i in range(5)]
assert v==[1,0,0,0,0]
B=z*4950+sum(y[j]*rhs[j] for j in range(8));assert B==Q(20762,27)
print('nontrivial character modulus squares >=1; 3D marginal Parseval >=152')
print('exact E3 lower',B,float(B),'integer',769,'maximum distance3 degree >=16')
