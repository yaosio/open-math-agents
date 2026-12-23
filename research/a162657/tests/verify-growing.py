from itertools import product
from math import gcd,prod
from sympy import isprime, nextprime
from sympy.ntheory.modular import crt
def val(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
def G(p,l):return (p**l-1)//(p-1)
def nextclass(z,M,B):
 q=z+M*max(0,1+(B-z)//M)
 while not isprime(q):q+=M
 assert q<2**64 # deterministic primality range in sympy
 return q
def test(S,K):
 B=max(S); d=int(nextprime(B))
 F={}
 for p in S:
  for j in range(1,K+1):
   mods=[p**(j+1),d]; res=[p**j-1,d-1]
   for q in S:
    if q==p:continue
    mods.append(4 if q==2 else q);res.append(1)
   z,M=map(int,crt(mods,res));r=nextclass(z,M,B)
   assert all(val(r+1,p0)==(j if p0==p else 1 if p0==2 else 0) for p0 in S)
   F[(p,j)]=r
 assert len(set(F.values()))==len(F)
 U=[]; base=10**15
 for r in F.values():
  q=nextclass(r-1,r,base)
  while q in U:q=nextclass(r-1,r,q)
  assert q<2*base-2
  U.append(q)
 u=prod(U);su=prod(q+1 for q in U)
 assert gcd(u,su)==1 and all(su%r==0 for r in F.values())
 ts={p:val(su,p) for p in S}
 count=0
 for a in product(range(4),repeat=len(S)):
  x={p:a0+ts[p]+(len(S)-1 if p==2 else 0) for p,a0 in zip(S,a)}
  j={p:next(j0 for j0 in range(1,K+1) if gcd(G(p,x[p]+j0+1),prod(S))==1) for p in S}
  C=prod(F[(p,j[p])] for p in S);sC=prod(F[(p,j[p])]+1 for p in S)
  assert su%C==0 and gcd(u,sC)==1 and gcd(u,C)==1
  e={p:a0+ts[p]+val(sC,p) for p,a0 in zip(S,a)}
  assert all(e[p]==x[p]+j[p] for p in S)
  R=prod(p**e[p] for p in S);sR=prod(G(p,e[p]+1) for p in S)
  assert gcd(sR,prod(S))==1 and gcd(sR,u)==1
  m=u*C*R; n=u*prod(p**a0 for p,a0 in zip(S,a))
  assert m//gcd(m,su*sC*sR)==n
  count+=1
 print('support',S,'helpers',len(F),'rough factors',len(U),'exact gcd cases',count)
for S,K in [((2,3),4),((2,3,5),6),((2,3,5,7),10),((2,3,7,11),8)]:test(S,K)
