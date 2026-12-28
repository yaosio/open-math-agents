"""Exact Burnside number of unlabeled tournaments, independent of nauty.
A permutation containing an even cycle reverses a pair under a power, so fixes
no tournament. For odd cycles, every orbit of unordered pairs can be oriented
in two independent ways; within a cycle l there are (l-1)/2 such orbits,
and between cycles a,b there are gcd(a,b) orbits."""
from collections import Counter
from math import factorial,gcd,prod
from itertools import combinations

def odd_parts(n,m=1):
 if n==0:yield ();return
 for k in range(m,n+1,2):
  for p in odd_parts(n-k,k):yield (k,)+p

def unlabeled(n):
 s=0
 for p in odd_parts(n):
  m=Counter(p);num=factorial(n)//prod(k**v*factorial(v) for k,v in m.items())
  e=sum((k-1)//2 for k in p)+sum(gcd(a,b) for a,b in combinations(p,2));s+=num*(1<<e)
 assert s%factorial(n)==0
 return s//factorial(n)
if __name__=='__main__':
 for n in range(1,14):print(n,unlabeled(n))
