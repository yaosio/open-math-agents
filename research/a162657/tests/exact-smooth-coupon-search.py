"""Exact rational monotone-row search on a prescribed finite prime support.
No bound on exponents is assumed. At each node, t< product of limiting
rows, so a finite uniform cutoff E with all-row product at E > t exists.
At least one remaining exponent < E. Split by first minimal exponent.
Timeout is explicitly inconclusive. Positive witnesses checked exactly."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod,gcd
from sympy import primerange
import signal,json,sys
@lru_cache(maxsize=100000)
def row(p,e):return Q(p**(e+1)-1,(p-1)*p**e)
@lru_cache(maxsize=300000)
def lim(P):return prod((Q(p,p-1) for p in P),start=Q(1))
def solve_support(P,t,mins,stats):
 stats[0]+=1
 if not P:return () if t==1 else None
 # Denominator of a product of rows has only their base primes.
 D=t.denominator;new=[]
 for p,m in zip(P,mins):
  k=0
  while D%p==0:D//=p;k+=1
  new.append(max(k,m))
 if D!=1:return None
 mins=tuple(new)
 low=prod((row(p,e) for p,e in zip(P,mins)),start=Q(1));L=lim(P)
 if t<low or t>=L:return None
 if t==low:return tuple(zip(P,mins))
 E=min(mins)+1
 while prod((row(p,max(e,E)) for p,e in zip(P,mins)),start=Q(1))<=t:E+=1
 for i,p in enumerate(P):
  for e in range(mins[i],E):
   # External numerator primes of this row cannot be cancelled
   # by any of the remaining denominators.
   num=row(p,e).numerator
   for r in P:
    while num%r==0:num//=r
   if t.numerator%num:continue
   Pt=P[:i]+P[i+1:];newmins=tuple(max(m,e+(j<i)) for j,m in enumerate(mins) if j!=i)
   tail=solve_support(Pt,t/row(p,e),newmins,stats)
   if tail is not None:return ((p,e),)+tail
 return None
def solve_fraction(p,A,F,seconds=15):
 target=Q(A,F);P=tuple(primerange(2,p));stats=[0]
 required=tuple(r for r in P if target.denominator%r==0)
 if prod((r**next(e for e in range(1,30) if target.denominator%r**(e+1)) for r in required),start=1)!=target.denominator:return dict(status='denominator unsupported',nodes=0)
 left=tuple(r for r in P if r not in required)
 def timeout(*_):raise TimeoutError
 signal.signal(signal.SIGALRM,timeout);signal.alarm(seconds)
 try:
  # smaller rank first
  for k in range(len(left)+1):
   for C in combinations(left,k):
    S=tuple(sorted(required+C))
    if target>=lim(S):continue
    out=solve_support(S,target,tuple(1 for _ in S),stats)
    if out is None:continue
    H=prod(q**e for q,e in out);sigma=prod((q**(e+1)-1)//(q-1) for q,e in out)
    assert Q(sigma,H)==target and H%p
    return dict(status='found',nodes=stats[0],rows=out,H=H,sigma=sigma,D=H//gcd(H,sigma))
  return dict(status='no smooth witness',nodes=stats[0])
 except TimeoutError:return dict(status='incomplete timeout',nodes=stats[0])
 finally:signal.alarm(0)
if __name__=='__main__':
 for p in [13,17,19,23,29,31,37,41,43,47]:
  P=tuple(primerange(2,p))
  for F in range(2,13):
   for A in range(p,int(F*lim(P))+1,p):
    if gcd(A,F)!=1:continue # covered by reduced stock divisor
    r=solve_fraction(p,A,F,8)
    print(json.dumps(dict(p=p,A=A,F=F,**r)),flush=True)
