"""Exact search for monotone paid exponent paths, allowing already
used primes to be increased. Each legal move preserves nσ(m)=mZ
and strictly increases Z; every prime of m was paid from earlier stock
hence ≤ Z. Thus Z≤4n² (ascendant rational row bound), no arbitrary
cutoff. Timeouts are explicitly inconclusive."""
from math import gcd
from sympy import factorint
from functools import lru_cache
import json,signal
@lru_cache(maxsize=200000)
def fac(n):return tuple((int(p),int(e)) for p,e in factorint(n).items())
def G(p,e):return (p**(e+1)-1)//(p-1)
def find(n,seconds=45):
 from sympy import divisors
 best=None
 seen=set();path=[];count=0
 def visit(Z,rows):
  nonlocal count
  assert Z<=4*n*n
  key=Z,rows
  if key in seen:return None
  seen.add(key);count+=1
  if gcd(Z,n)==1:
   ep=dict(rows).get(17,0);L=ep+1;A=G(17,ep)
   g=next(j for j in divisors(L) if Z*G(17,j-1)%A==0)
   if 10%g==0:return list(path)
  R=dict(rows)
  options=[]
  for p,k in fac(Z):
   e=R.get(p,0)
   for delta in range(1,k+1):
    if (e+1)%delta:continue
    old=G(p,e);new=G(p,e+delta);num=Z*new;den=p**delta*old
    if num%den:continue
    Z1=num//den
    assert Z1>Z
    R1=tuple(sorted((R|{p:e+delta}).items()))
    options.append((p,e,delta,Z1,R1))
    break # exact least legal increment at this prime
  # revisit/cycle first, then reduce target residual, then quick credit.
  options.sort(key=lambda x:(gcd(n,x[3]),x[1]==0,-x[3]))
  for p,e,delta,Z1,R1 in options:
   path.append((p,e,delta,Z,Z1))
   ret=visit(Z1,R1)
   if ret is not None:return ret
   path.pop()
  return None
 def timeout(*_):raise TimeoutError
 signal.signal(signal.SIGALRM,timeout);signal.alarm(seconds)
 try:
  r=visit(n,())
 except TimeoutError:return dict(n=n,status='incomplete timeout',states=count)
 finally:signal.alarm(0)
 if r is None:return dict(n=n,status='no monotone paid exponent path',states=count)
 rows={};Z=n
 for p,e,d,Z0,Z1 in r:
  assert rows.get(p,0)==e and Z==Z0 and Z*G(p,e+d)==Z1*p**d*G(p,e)
  rows[p]=e+d;Z=Z1
 m=s=1
 for p,e in rows.items():m*=p**e;s*=G(p,e)
 assert n*s==m*Z and m//gcd(m,s)==n
 return dict(n=n,status='witness',states=count,m=m,sigma=s,path=r,revisits=sum(e>0 for p,e,d,_,_ in r))
if __name__=='__main__':
 print(json.dumps(find(17**8*101,60)),flush=True)
