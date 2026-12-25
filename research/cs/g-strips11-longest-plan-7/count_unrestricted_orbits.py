"""Exact count of normalized-start transition graphs up to switch relabeling."""
from math import gcd,factorial,prod
from collections import Counter
from itertools import permutations,product
def partitions(n,k=1):
 if n==0:yield ()
 for a in range(k,n+1):
  for p in partitions(n-a,a):yield (a,)+p
def fix(p):
 return prod((3**(sum(gcd(d,l)for d in p)-1)+1)**2 for l in p)
def orbit_count(n,verbose=False):
 total=0
 for p in partitions(n):
  mult=factorial(n)//prod(d**k*factorial(k)for d,k in Counter(p).items())
  f=fix(p);total+=mult*f
  if verbose:print('cycle type',p,'permutations',mult,'fixed graphs',f)
 assert total%factorial(n)==0
 return total//factorial(n)
def cyc(pi):
 seen=set();p=[]
 for i in range(len(pi)):
  if i in seen:continue
  a=i;k=0
  while a not in seen:seen.add(a);a=pi[a];k+=1
  p.append(k)
 return tuple(sorted(p))
# Independent exact n=2 action-mask graph enumeration: each effect's other-switch guard is none, literal 0/1 or unconditional.
n=2
U=list(product(range(4),repeat=4))
def rel(g,pi):
 out=[None]*4
 for i in range(2):
  for s in range(2):out[2*pi[i]+s]=g[2*i+s]
 return tuple(out)
orbs={min(rel(g,p)for p in permutations(range(2)))for g in U}
assert len(orbs)==orbit_count(2)
for pi in permutations(range(2)):assert sum(rel(g,pi)==g for g in U)==fix(cyc(pi))
for n in range(1,8):print('n',n,'labeled normalized graphs',(3**(n-1)+1)**(2*n),'switch-permutation orbits',orbit_count(n,verbose=n==7))
