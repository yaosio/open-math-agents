from itertools import product
from random import Random
from math import gcd,prod
from sympy import isprime,nextprime
from sympy.ntheory.modular import crt
def val(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
def G(p,l):return (p**l-1)//(p-1)
def cls(z,M,B):
 q=z+M*max(0,1+(B-z)//M)
 while not isprime(q):q+=M
 assert q<2**64
 return q
S0=(2,3,5);K=6
# Select a coupon only after choosing the first two donor primes? In this
# finite test use S0=(2,3), full menu paid by a single CRT donor.
S0=(2,3);K=2;F={}
for j in product(range(1,K+1),repeat=len(S0)):
 z,M=map(int,crt([p**(k+1) for p,k in zip(S0,j)],[p**k-1 for p,k in zip(S0,j)]))
 F[j]=cls(z,M,5)
M=prod(F.values());E=max(F.values())+1
rng=Random(3025056);passed=failed=0
q=cls(M-1,M,10**12)
for _ in range(100):
 U=[q,int(nextprime(q+100000))]
 u=prod(U);su=prod(r+1 for r in U);assert gcd(u,su)==1
 S1=sorted(set(int(nextprime(rng.randrange(max(E+1,1000),max(E+1,1000)+10000))) for _ in range(4)),reverse=True)
 e={}; grows={}
 for p in S1:
  e[p]=1+val(su,p)+sum(val(g,p) for g in grows.values());grows[p]=G(p,e[p]+1)
 R1=prod(p**e[p] for p in S1);s1=prod(grows.values());V=u*R1;sv=su*s1;N1=prod(S1)
 if V//gcd(V,sv)!=u*N1:continue
 for a in product(range(5),repeat=len(S0)):
  x=[a0+val(sv,p) for a0,p in zip(a,S0)]
  j=tuple(next(k for k in range(1,K+1) if gcd(G(p,b+k+1),prod(S0))==1) for p,b in zip(S0,x))
  r=F[j];assert sv%r==0
  E0=[b+k for b,k in zip(x,j)];R0=prod(p**e0 for p,e0 in zip(S0,E0));s0=prod(G(p,e0+1) for p,e0 in zip(S0,E0))
  m=V*r*R0;sm=sv*(r+1)*s0
  n=u*N1*prod(p**a0 for p,a0 in zip(S0,a))
  if gcd(u*N1,s0)==1:
   assert m//gcd(m,sm)==n
   passed+=1
  else:failed+=1
 q=cls(M-1,M,q)
print('Exact mixed core target checks:',passed,'rejected upward leaks:',failed)
