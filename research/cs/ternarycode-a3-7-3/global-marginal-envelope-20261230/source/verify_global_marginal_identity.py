"""Exact dual check of E3 upper from published mixed-code shortening bounds."""
from math import comb
from fractions import Fraction as F
from itertools import product
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
E=list(range(3,8))
# Fourier nonnegative baseline: 100 codewords => every character sum
# a+b*zeta+c*zeta² has squared norm at least1 (counts sum100).
# Therefore 100*K_j(0)+2 sum E_d K_j(d)>=K_j(0).
rows=[([-2*K(k,i) for i in E],99*K(k,0),v) for k,v in [(3,F(-1,162)),(4,F(-1,243)),(7,F(-5,486))]]
rows.append(([2*(7-i) for i in E],None,F(-5,81)))
rows.append(([1]*5,4950,F(40,243)))
assert [sum(F(a[j])*v for a,b,v in rows) for j in range(5)]==[-1,0,0,0,0]
for low,high in [(24,38),(26,38),(30,37)]:
 P=[p for p in product(range(low,high+1),repeat=3) if sum(p)==100]
 M=max(sum(x*x for x in p) for p in P);mn=min(sum(x*x for x in p) for p in P)
 value=-sum((b if b is not None else 7*(M-100))*v for a,b,v in rows)
 print('coordinate counts',low,high,'types',len(P),'sum square min/max',mn,M,'E3 exact upper',value,'integer',int(value))
