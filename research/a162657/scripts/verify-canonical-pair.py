"""Independently replay the generic gate/core classification and exact
37,73 no-squarefree-unit path certificate. Tests are not the Lean proof."""
from math import gcd
from sympy import n_order, primerange, factorint, isprime

def val(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k

def G(p,L):return (p**L-1)//(p-1)
def gate(p,q):return int(p if q%p==1 else n_order(q,p))
checks=0;found=0
for p in primerange(3,100):
 for q in primerange(p+1,110):
  d,e=gate(p,q),gate(q,p)
  alpha,beta=val(G(q,d),p),val(G(p,e),q)
  assert alpha*beta<d*e
  if (alpha,beta)!=(1,1) or e<3:continue
  a,b=e-2,d-1
  for j,k in [(0,0),(1,0),(0,1)]:
   Xmax=(d*e*(a+j)+e*(b+k+1)+1)//(d*e-1)
   Ymax=(d*e*(b+k)+d*(a+j+1)+1)//(d*e-1)
   got=set()
   for x in range(a,Xmax+1):
    y=b+val(G(p,x+1),q)+k
    if y<=Ymax and x==a+val(G(q,y+1),p)+j:got.add((x,y))
   want=set() if j==k==0 else {(e,d-1),(e-1,d)} if j==1 else {(e-2,d)}|({(e-1,d+1)} if d==2 else set())
   assert got==want,(p,q,j,k,got,want)
   checks+=1;found+=len(got)
print('exact pair/credit configurations',checks,'target cores',found)
# Exact no-squarefree-one-unit certificate for target 37^7*73.
p,q=37,73
for x,y in [(9,1),(8,2),(7,2),(8,3)]:
 stock=G(p,x+1)*G(q,y+1);fs=factorint(stock)
 assert all(r<2**64 and isprime(r) for r in fs)
 assert stock==__import__('math').prod(int(r)**e for r,e in fs.items())
 U=set(map(int,fs))-{p,q};U|={2,3};queue=list(U)
 for r in queue:
  assert (r+1)%p and (r+1)%q,(x,y,r)
  fac=factorint(r+1);assert all(t<2**64 and isprime(t) for t in fac)
  assert r+1==__import__('math').prod(int(t)**e for t,e in fac.items())
  for s in map(int,fac):
   if s not in U:U.add(s);queue.append(s)
 assert not U&{p,q}
 print('exact closed quiet stock',x,y,sorted(U))
# A powered 2^8 and neutral stock primes repair the same canonical target.
f={37:7,73:2,2:8,3:1,5:1,19:1};from math import prod
m=prod(p**e for p,e in f.items());sig=prod(G(p,e+1) for p,e in f.items())
assert m//gcd(m,sig)==37**7*73
print('explicit one-target-credit powered witness verified',f)
