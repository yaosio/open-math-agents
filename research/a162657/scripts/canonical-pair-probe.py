from sympy import n_order, factorint, isprime, divisors
from collections import deque
from math import gcd,prod

def v(n,p):
 e=0
 while n%p==0:n//=p;e+=1
 return e

def row(p,L):return (p**L-1)//(p-1)

def roots(base,L):
 c={};out=set();complete=True
 for d in divisors(L):
  d=int(d);V=base**d-1
  for j in divisors(d)[:-1]:V//=c[int(j)]
  c[d]=V
  if d==1:continue
  f=factorint(V,limit=3000)
  for r in f:
   r=int(r)
   if r<2**64 and isprime(r):out.add(r)
   else:complete=False
 return out,complete

def solve(p,q,a,b,x,y,delta):
 R1,c1=roots(p,x+1);R2,c2=roots(q,y+1);Q={p,q};rs=(R1|R2)-Q
 terminal=p if delta==1 else q
 parent={r:None for r in rs};qu=deque(sorted(rs))
 complete=c1 and c2
 while qu:
  r=qu.popleft();c=(v(r+1,p),v(r+1,q))
  if c==((1,0) if terminal==p else (0,1)):
   H=[];s=r
   while s is not None:H.append(s);s=parent[s]
   m=p**x*q**y*prod(H);sig=row(p,x+1)*row(q,y+1)*prod(r+1 for r in H)
   assert m//gcd(m,sig)==p**a*q**b
   return H[::-1],complete
  if c!=(0,0):continue
  ff=factorint(r+1,limit=3000)
  for s in ff:
   s=int(s)
   if not isprime(s):complete=False;continue
   if s<r and s not in Q and s not in parent:parent[s]=r;qu.append(s)
 return None,complete
pairs=[(3,7),(3,19),(19,37),(31,61),(37,73),(101,107),(103,109),(109,113),(127,131),(331,661)]
for p,q in pairs:
 d=int(p if q%p==1 else n_order(q,p));e=int(n_order(p,q));a=e-2;b=d-1
 cores=[(e,d-1,1),(e-1,d,1),(e-2,d,2)]+([(e-1,d+1,2)] if d==2 else [])
 print('pair',p,q,'d,e',d,e,'canonical target exponents',a,b,flush=True)
 for x,y,j in cores:
  H,c=solve(p,q,a,b,x,y,j)
  print('core',x,y,'credit',j,'path',H,'full root/branch enumeration',c,flush=True)
