"""Exact count of all height states and rotation classes for constant-interior
uniform-contact metric v=[n,0,c,...,c], 0<=2c<=n. Generalizes n=3,c=1.
No graph/walk existence is implied.
"""
from collections import Counter
from math import gcd
def raw(k,n,c):
 assert k>=1 and 0<=2*c<=n
 S=n-2*c
 D={(0,0):1}
 for _ in range(k-1):
  E=Counter()
  for (mn,mx),cnt in D.items():
   for p in range(mx-c,mn+S+c+1):
    E[min(p,mn),max(p,mx)]+=cnt
  D=E
 return sum(D.values())
def phi(q):return sum(gcd(i,q)==1 for i in range(1,q+1))
def quotient(k,n,c):
 S=n-2*c;g=gcd(k,S)
 numerator=sum(phi(q)*raw(k//q,2*c+S//q,c)for q in range(1,g+1)if g%q==0)
 assert numerator%k==0
 return numerator//k
def brute(k,n,c):
 from itertools import product
 S=n-2*c;seen=set();count=0
 for p in product(range(-c,S+c+1),repeat=k-1):
  p=(0,)+p+(S,);y=tuple(p[i+1]-p[i]for i in range(k))
  if not all(-c<=sum(y[(i+j)%k]for j in range(l))<=S+c for i in range(k)for l in range(1,k)):continue
  count+=1;seen.add(min(y[i:]+y[:i]for i in range(k)))
 return count,len(seen)
if __name__=='__main__':
 for n in range(2,7):
  for c in range(n//2+1):
   for k in range(2,6):
    a,b=brute(k,n,c);assert (raw(k,n,c),quotient(k,n,c))==(a,b),(n,c,k,a,b)
 print('All 56 small raw and rotation-quotient comparisons passed.')
 for k in (5,8,10,15,20):
  assert raw(k,3,1)==k*2**(k-1) and quotient(k,3,1)==2**(k-1)
  print(k,'order3',raw(k,3,1),quotient(k,3,1),'order4,c1',raw(k,4,1),quotient(k,4,1),'order4,c2',raw(k,4,2),quotient(k,4,2))
