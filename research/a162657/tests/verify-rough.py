from itertools import product
from math import gcd,prod,factorial
from sympy import isprime
from sympy.ntheory.modular import crt
def v(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
def G(p,l):return (p**l-1)//(p-1)
def nextclass(z,M,B):
 q=z+M*max(0,1+(B-z)//M)
 while not isprime(q):q+=M
 return q
def pool(S):
 K=factorial(len(S)); F={}
 for j in product(range(1,K+1),repeat=len(S)):
  z,M=map(int,crt([p**(a+1) for p,a in zip(S,j)],[p**a-1 for p,a in zip(S,j)]))
  r=nextclass(z,M,max(S)+2)
  assert tuple(v(r+1,p) for p in S)==j
  F[j]=r
 return F
def run():
 count=0; rank3=0
 for S in [(2,), (3,), (2,3),(2,5),(3,5),(5,7)]:
  K=factorial(len(S)); F=pool(S); M=prod(F.values()); B=max(max(S),max(F.values())+1)
  # large donor and extra prime, with no cross-cancellation
  q=nextclass(M-1,M,max(B,10**6))
  for _ in range(4):
   t=nextclass(1,2,q+10000)
   while (t+1)%q==0:t=nextclass(1,2,t)
   for U in [(q,),(q,t)]:
    u=prod(U); sigU=prod(p+1 for p in U); assert gcd(u,sigU)==1
    assert all(sigU%r==0 for r in F.values())
    ts=[v(sigU,p) for p in S]
    for a in product(range(6),repeat=len(S)):
     C=[a0+t0 for a0,t0 in zip(a,ts)]
     assert all(gcd(u,G(p,e+1))==1 for p,c in zip(S,C) for e in range(c+K+1))
     j=tuple(next(k for k in range(1,K+1) if gcd(G(p,c+k+1),prod(S))==1) for p,c in zip(S,C))
     r=F[j]; e=[c+k for c,k in zip(C,j)]
     m=u*r*prod(p**b for p,b in zip(S,e))
     sigma=sigU*(r+1)*prod(G(p,b+1) for p,b in zip(S,e))
     target=u*prod(p**b for p,b in zip(S,a))
     assert m//gcd(m,sigma)==target
     count+=1
     if len(U)+sum(b>0 for b in a)>=3:rank3+=1
   q=nextclass(M-1,M,q)
 print('Exact independent gcd checks:',count,'of which rank >=3:',rank3)
if __name__=='__main__':run()
