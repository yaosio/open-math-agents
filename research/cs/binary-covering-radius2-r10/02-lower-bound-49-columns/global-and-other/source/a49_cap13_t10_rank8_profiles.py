"""Exact R_inside direction-orbit profile filter for rank8 D10 under cap13."""
from math import comb
from itertools import product
from functools import lru_cache
J={0:[0,2,3,4,5,6,8],2:[1,2,4,5,6,7,8],4:[1,2,3,5,7,8],6:[2,3,6,8],8:[5]}
def C(n,k):return comb(n,k)if 0<=k<=n else 0
def odd_count(d,o,a,b,i,j):
 return sum(C(i,u)*C(d-i,a-u)*C(j,v)*C(o-j,b-v) for u in range(i+1) for v in range(j+1)if (u+v)%2)
def profiles(n,k,base=()):
 if k==1:yield base+(n,);return
 for x in range(n+1):yield from profiles(n-x,k-1,base+(x,))
@lru_cache(None)
def sums(vals,n):
 z={1:0}
 # possible count-sums by polynomial bitset
 a=sum(1<<v for v in vals);b=1
 for _ in range(n):b=0 if not b else __import__('functools').reduce(int.__or__,(b<<v for v in vals),0)
 return b
for d in [4,6,8,10]:
 o=10-d
 P=[(i,j) for i in range(d//2+1)for j in range(o+1)if (i+j)%2==0 and (i,j)!=(0,0)]
 Cc=[]
 for a in range(0,d+1,2):
  for b in range(o+1):
   if (a,b)==(0,0)or (a,b)>(d-a,o-b):continue
   div=2 if (a,b)==(d-a,o-b) else 1
   n=C(d,a)*C(o,b)//div
   k=abs(10-2*(a+b));assert k in J
   row=[odd_count(d,o,a,b,i,j)//div for i,j in P]
   Cc.append((a,b,n,k,row,sums(tuple(J[k]),n)))
 assert sum(n for a,b,n,k,r,s in Cc)==255
 survivors=[]
 for p in profiles(8,len(P)):
  if all(mask>>sum(x*y for x,y in zip(p,r))&1 for a,b,n,k,r,mask in Cc):survivors.append(p)
 print('d',d,'types',P,'profiles',len(survivors),'examples',survivors[:3])
