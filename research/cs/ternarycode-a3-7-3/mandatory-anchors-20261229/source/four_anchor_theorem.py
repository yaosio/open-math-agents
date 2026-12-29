"""Exact mandatory-anchor theorem for size100 distance-three ternary code.
Delsarte nonnegative character-square constraints give E3 >=740.329..., hence
the maximum distance3 degree is at least15. Pigeonhole over 21 coordinate pairs:
15*3>2*21, so some pair occurs in >=3 neighbors. Distinct sign pairs are forced,
and coordinate relabeling yields one of two explicit four-word anchors.
"""
from fractions import Fraction as Q
from itertools import combinations,product,permutations
from math import comb
import json
n=7;M=100
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(n-i,k-j) for j in range(k+1))
# LP dual exact rationals: nonpositive multipliers in <= constraints -K*E<=50K(k,0)
y=[-Q(4,27),-Q(5,81),-Q(4,243),Q(0),Q(0),-Q(1,243),Q(0)]
z=Q(70,243)
v=[z+sum(y[k-1]*(-K(k,i)) for k in range(1,8)) for i in range(3,8)]
assert all(a<=int(i==3) for i,a in enumerate(v,3)),v
B=z*4950+sum(y[k-1]*50*K(k,0) for k in range(1,8))
assert B>700
print('dual coefficients',v,'exact E3 bound',B,float(B),'integer lower',(B.numerator+B.denominator-1)//B.denominator)
A=['0000000','1110000','1201000','2100100']
B0=['0000000','1210000','2120000','1101000']
P=list(product(range(3),repeat=7))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
for L in (A,B0):
 W=[tuple(map(int,x)) for x in L];assert all(hd(a,b)>=3 for a,b in combinations(W,2))
 eligible=[w for w in P if w not in W and all(hd(w,a)>=3 for a in W)]
 print(L,'eligible non-anchor',len(eligible))
