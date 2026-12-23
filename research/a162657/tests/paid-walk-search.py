"""Exact distinct-prime residual path search with proven 4*n^2 state bound.
A negative result excludes all acyclic witnesses, not arbitrary cyclic ones.
The target-prime pruning uses the fact no later step may spend a used prime.
"""
from math import gcd
from sympy import factorint
from functools import lru_cache

def sigpow(r,e):return (r**(e+1)-1)//(r-1)

def search(n):
 seen=set();count=0
 @lru_cache(None)
 def fac(z):return tuple((int(p),int(e)) for p,e in factorint(z).items())
 def visit(z,used):
  nonlocal count
  assert 0<z<=4*n*n
  if gcd(z,n)==1:return []
  key=(z,used)
  if key in seen:return None
  seen.add(key);count+=1
  if any(n%p==0 and z%p==0 for p in used):return None
  for r,e in sorted(fac(z),reverse=True):
   if r in used:continue
   for j in ([e] if n%r==0 else range(1,e+1)):
    w=z//r**j*sigpow(r,j)
    tail=visit(w,used|frozenset([r]))
    if tail is not None:return [(r,j,w)]+tail
  return None
 path=visit(n,frozenset())
 if path is None:return {'n':n,'result':'no paid walk','states':count,'factorizations':fac.cache_info().misses}
 R=1;S=1
 for r,e,Z in path:R*=r**e;S*=sigpow(r,e);assert n*S==R*Z
 assert R//gcd(R,S)==n
 return {'n':n,'result':'exact witness','states':count,'path':path,'m':R}
if __name__=='__main__':
 for n in [6,30,90,210,17**39*41**2,17**20*43**2]:
  print(search(n),flush=True)
