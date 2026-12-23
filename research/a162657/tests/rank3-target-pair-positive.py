"""Positive-only search for p=17 and q=101 in one SCC with
one extra powered helper, plus arbitrary small adjusted exponents."""
from sympy import factorint,isprime
from functools import lru_cache
import math
p,q=17,101;n=p**8*q
def v(p,z):
 a=0
 while z%p==0:z//=p;a+=1
 return a
def G(p,L):return (p**L-1)//(p-1)
@lru_cache(None)
def fac(x):return tuple(int(r) for r in factorint(x,limit=2000) if isprime(r))
count=0
for x in range(8,65):
 PX=G(p,x+1)
 for y in range(1,33):
  QY=G(q,y+1)
  cp=x-8-v(p,QY);cq=y-1-v(q,PX)
  if cp<0 or cq<0:continue
  F=PX*QY
  for r in set(fac(PX))|set(fac(QY)):
   if r in (p,q):continue
   for f in range(1,v(r,F)+1):
    R=G(r,f+1);count+=1
    if v(p,R)!=cp or v(q,R)!=cq:continue
    m=p**x*q**y*r**f
    sigma=PX*QY*R
    assert m//math.gcd(m,sigma)==n
    print('FOUND',x,y,r,f,m,'attempts',count,flush=True)
    raise SystemExit
 print('tested p exponent',x,'candidates',count,flush=True)
print('No witness in explored candidates only',count)
