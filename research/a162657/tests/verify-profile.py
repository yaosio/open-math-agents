from math import prod,gcd
from sympy import nextprime, isprime, factorint
from sympy.ntheory.modular import crt
def val(n,p):
 e=0
 while n%p==0:n//=p;e+=1
 return e
def sigma(n): return prod((p**(e+1)-1)//(p-1) for p,e in factorint(n).items())
def test():
 count=0
 for S in [(2,), (3,), (2,3), (3,5), (2,3,5)]:
  for u in (1,7,11,13,17,19,23,29,31,7*11,11*19,13*17,29*31):
   assert gcd(u,prod(S))==1
   for a in (0,1,2,3):
    t=[val(sigma(u),p) for p in S]
    j=[]
    for p,t0 in zip(S,t):
     j.append(next(k for k in range(1,1+__import__('math').factorial(len(S))) if all(sum(pow(p,i,r) for i in range(a+t0+k+1))%r for r in S)))
    e=[a+b+c for b,c in zip(t,j)]
    R=prod(p**v for p,v in zip(S,e))
    assert R<=prod(p**(a+__import__('math').factorial(len(S))) for p in S)*sigma(u)
    assert gcd(sigma(R),prod(S))==1
    mods=[p**(k+1) for p,k in zip(S,j)]
    z,N=map(int,crt(mods,[p**k-1 for p,k in zip(S,j)]))
    assert gcd(z,N)==1
    C=max(u,sigma(u),max(S),sigma(R))
    q=z+N*max(0,1+(C-z)//N)
    while not isprime(q):q+=N
    m=u*q*R; sig=sigma(u)*(q+1)*sigma(R); D=m//gcd(m,sig)
    assert all(val(D,p)==a for p in S) and val(D,q)==1
    count+=1
 print('Exact independently checked CRT/quiet-window/gcd cases:',count)
if __name__=='__main__':test()
