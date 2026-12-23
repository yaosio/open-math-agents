from itertools import product
from random import Random
from math import gcd,prod
from sympy import isprime,nextprime,primerange,factorint
from sympy.ntheory.modular import crt
def v(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
def G(p,l):return (p**l-1)//(p-1)
def cls(z,M,B):
 q=z+M*max(0,1+(B-z)//M)
 while not isprime(q):q+=M
 assert q<2**64
 return q
# Exact shared-gate silence and independent CRT conditional measure.
tests=0
for Q in (2,6,30,210):
 for d in range(2,101):
  hits=sum((x+Q-x%Q+1)%d==0 for x in range(Q*d))
  assert hits==(Q if gcd(Q,d)==1 else 0)
  tests+=1
print('exact shifted-length period/count checks',tests)
P=(2,3);D=3;E=3;Q=6;M=13;extra=17
F={}
for j in product(range(1,Q+1),repeat=len(P)):
 ps=[p**(a+1) for p,a in zip(P,j)]+list(primerange(D+1,M+1))+[extra]
 rs=[p**a-1 for p,a in zip(P,j)]+[1]*(len(ps)-len(P)-1)+[extra-1]
 z,C=map(int,crt(ps,rs));r=cls(z,C,M)
 assert tuple(v(r+1,p) for p in P)==j and r>M
 assert all(q<=D or q>M for q in factorint(r+1))
 F[j]=r
base=10**15;U=[]
for r in F.values():
 q=cls(r-1,r,base)
 while q in U:q=cls(r-1,r,q)
 assert q<2*base-2
 U.append(q)
u=prod(U);su=prod(q+1 for q in U);assert gcd(u,su)==1 and all(su%r==0 for r in F.values())
unsafe=set(F.values())
for r in F.values():unsafe.update(p for p in factorint(r+1) if p>D)
rng=Random(162657);good=fail=0
for _ in range(100):
 S=sorted(set(int(nextprime(rng.randrange(D+1,1000))) for _ in range(5))-unsafe,reverse=True)
 es={};rows={}
 for p in S:
  es[p]=1+v(su,p)+sum(v(s,p) for s in rows.values());rows[p]=G(p,es[p]+1)
 R1=prod(p**es[p] for p in S);sr1=prod(rows.values());V=u*R1;sv=su*sr1;N1=prod(S)
 if V//gcd(V,sv)!=u*N1:continue
 for a in product(range(4),repeat=len(P)):
  xs=[t+v(sv,p) for t,p in zip(a,P)]
  js=tuple(Q-x%Q for x in xs);r=F[js]
  fs=[x+j for x,j in zip(xs,js)]
  assert all(f%Q==0 for f in fs)
  R0=prod(p**f for p,f in zip(P,fs));sr0=prod(G(p,f+1) for p,f in zip(P,fs))
  assert gcd(sr0,prod(P))==1 and gcd(V,r)==1 and gcd(u*N1,r+1)==1 and sv%r==0
  target=u*N1*prod(p**t for p,t in zip(P,a))
  m=V*r*R0;sm=sv*(r+1)*sr0
  if gcd(u*N1,sr0)==1:
   assert m//gcd(m,sm)==target
   good+=1
  else:
   assert m//gcd(m,sm)!=target
   fail+=1
print('Exact density-one two-stage witness tests:',good,'rejected receiver leaks:',fail)
