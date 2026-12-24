"""Adversarial high-valuation experiment, not random sampling.
For every odd prime pair <=151 choose both initial carries divisible by
their opposite return gates, so both direct serial target-only attempts
necessarily fail. Then solve the full target-only fixed point exactly,
using the linear bound from LTE then logarithmic correction bound.
Lengths can have hundreds of digits, but no geometric giant powers
are formed beyond computation of each base LTE valuation.
"""
from math import isqrt
import csv,collections
def primes(N):return [p for p in range(3,N+1,2) if all(p%d for d in range(2,isqrt(p)+1))]
def v(n,p):
 e=0
 while n and n%p==0:n//=p;e+=1
 return e
def gate(base,r):
 if base%r==1:return r,1 # at length r, G_base(r) has r-valuation 1
 d=1;x=base%r
 while x!=1:d+=1;x=x*base%r
 return d,v(base**d-1,r)
def credit(length,d,C,r):
 return C+v(length//d,r) if length%d==0 else 0
P=primes(151);counts=collections.Counter();rows=[];certified_shape=0
for p in P:
 for q in P:
  if q<=p:continue
  d,C=gate(q,p);e,D=gate(p,q)
  for lift1,lift2 in [(0,0),(1,0),(0,1),(1,1)]:
   k=(-C)%e+lift1*e; l=(-D)%d+lift2*d
   b=d*p**k-1;a=e*q**l-1
   F=lambda y:credit(y+1,d,C,p)
   H=lambda x:credit(x+1,e,D,q)
   # These checks are essential: both direct attempts must fail.
   assert F(b)>0 and H(a)>0 and F(b)%e==0 and H(a)%d==0
   assert H(a+F(b))>0 and F(b+H(a))>0
   cap=2*max(a+C,b+D)+1
   K=(cap+1).bit_length()
   sols=[]
   for u in range(C+K+1):
    x=a+u;y=b+H(x)
    if y<=cap and x<=cap and x==a+F(y):sols.append((u,y-b))
   status='mutual' if sols else 'none';counts[status]+=1
   # Conditions of Lean RevisitHighCarryBarrier.double_active_impossible.
   # The bound uses 2*max(a+C,b+D)+2 < 2^(K+1).
   assert 2*max(a+C,b+D)+2 < 2**(K+1)
   shape=(C<=e and D<=d and (C<e or D<d)
          and (C+K<e*q**l or (a+1)//e==1)
          and (D+K<d*p**k or (b+1)//d==1))
   if shape:
    certified_shape+=1
    assert not sols
   rows.append((p,q,d,e,C,D,k,l,a,b,F(b),H(a),status,';'.join(f'{u}:{w}' for u,w in sols)))
with open('revisit-high-carry-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','d','e','C','D','k','l','a','b','initial_p_credit','initial_q_credit','status','solutions_corrections']);w.writerows(rows)
print('counts',counts,'matching Lean theorem hypotheses',certified_shape)
print('outcome by carry divisibility base',collections.Counter((r[4]%r[3]==0,r[5]%r[2]==0,r[12]) for r in rows))
print('first mutual',next((r for r in rows if r[12]=='mutual'),None))
print('first none',next((r for r in rows if r[12]=='none'),None))
