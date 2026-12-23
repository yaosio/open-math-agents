from random import Random
from math import gcd,prod
from sympy import nextprime
rng=Random(162657)
def v(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
def G(p,l):return (p**l-1)//(p-1)
checked=fail=0;active=0
for test in range(500):
 S=sorted(set(int(nextprime(rng.randrange(31,500))) for _ in range(rng.randrange(2,12))),reverse=True)
 U=set(int(nextprime(rng.randrange(10**7,10**7+1000000))) for _ in range(rng.randrange(15,35)))
 u=prod(U);su=prod(q+1 for q in U)
 assert gcd(u,su)==1
 t={p:v(su,p) for p in S};e={};Grows={}
 for p in S:
  e[p]=1+t[p]+sum(v(Grows[q],p) for q in Grows)
  Grows[p]=G(p,e[p]+1)
 R=prod(p**e[p] for p in S);sR=prod(Grows.values())
 upward=any(Grows[p]%q==0 for p in S for q in S if q>p)
 safe=gcd(u,sR)==1
 D=u*R//gcd(u*R,su*sR)
 n=u*prod(S)
 if not upward and safe:
  assert D==n
  checked+=1
  active+=any(e[p]>1 for p in S)
 else:
  fail+=1
  assert D!=n # here absence of no-upward/safety is an actual loss
print('exact targets:',checked,'with cancellation repair:',active,'not certified:',fail)
