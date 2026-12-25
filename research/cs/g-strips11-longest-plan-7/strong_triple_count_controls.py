"""Check restricted guard joint distribution and closure recurrence on small
examples independently. The weighted triple table is separately replayed in C++."""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import comb
F=730
def restrict(z,positions):
 if z==729:return 9
 a=[z//(3**i)%3 for i in range(6)]
 return a[positions[0]]+3*a[positions[1]]
for B,m in (([2,3],9),([0,2],27)):
 h=Counter((restrict(z,[0,1]),restrict(z,B))for z in range(730))
 want={(a,b):m for a,b in product(range(9),repeat=2)if B[0]!=0 or a%3==b%3};want[9,9]=1
 assert h==want
print('PASS direct all 730 joint guard projections for both overlaps')
# Small n=4: seed controllable variables 0,1, outside variables 2,3.
# Exhaust all canonical functions for four outside guard rows: 28^4.
n=4;K=3**(n-1)+1
def gset(e):
 others=[i for i in range(n)if i!=e];L=[sum(1<<i for i,q in zip(others,z)if q)for z in product(range(3),repeat=n-1)]
 return L+[(1<<n)-1]
C=Counter()
A,B=gset(2),gset(3)
for x,y,z,w in product(A,A,B,B):
 s=3
 while True:
  t=s
  if x&s and y&s:t|=4
  if z&s and w&s:t|=8
  if t==s:break
  s=t
 C[s.bit_count()]+=1
p={k:Fraction(K-3**(n-1-k),K)**2 for k in (2,3)}
f={2:Fraction(1)}
for k in (3,4):f[k]=1-sum(comb(k-2,j-2)*f[j]*(1-p[j])**(k-j)for j in range(2,k))
for j in (2,3,4):
 q=comb(2,j-2)*f[j]*(1-p[j])**(4-j)if j<4 else f[4]
 assert q==Fraction(C[j],K**4),(j,q,C[j])
print('PASS 614656 exhaustive small closure assignments match recurrence')
