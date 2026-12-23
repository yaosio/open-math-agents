"""Positive-only search for rank-three SCC on 17^8*101:
q row 101^1 first, then p=17, 2^e and a single odd helper r^f.
Enumerates known prime factors of both source rows. No negative theorem."""
import math
from functools import lru_cache
from sympy import factorint,isprime
p,q=17,101;n=p**8*q
def v(p,z):
 a=0
 while z%p==0:z//=p;a+=1
 return a
def G(p,L):return (p**L-1)//(p-1)
@lru_cache(None)
def fac(x):
 return tuple(int(r) for r in factorint(x,limit=2000) if isprime(r))
count=0
for e in range(1,193):
 B=G(2,e+1)
 if B%q==0:continue
 j0=v(p,B)
 for jr in range(0,13):
  a=9+j0+jr
  P=G(p,a+1)
  if P%q==0:continue
  F=P*B*102
  for r in set(fac(P))|set(fac(B))|{3}:
   if r in (2,p,q):continue
   for f in range(1,v(r,F)+1):
    R=G(r,f+1)
    if v(p,R)!=jr or R%q==0:continue
    count+=1
    if (P*102*R)%(2**e):continue
    m=p**a*q*2**e*r**f
    sigma=P*102*B*R
    assert m//math.gcd(m,sigma)==n
    print('FOUND',a,e,r,f,m,'attempts',count,flush=True)
    raise SystemExit
 if e%16==0: print('tested binary exponent',e,'checked stock conditions',count,flush=True)
print('No witness in explored candidates only',count)
