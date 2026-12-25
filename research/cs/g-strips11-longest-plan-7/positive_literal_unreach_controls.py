"""Tiny complete enumeration of positive guard rows verifying conditional
activation closure recurrences for all nonempty-target choices."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
for n in (2,3,4):
 F=3**(n-1)+1
 # independent closure via literal graph (initial negatives true)
 rows=[]
 for i in range(n):
  U=[j for j in range(n)if j!=i]
  x=[]
  for z in product(range(3),repeat=n-1):
   root=any(q==1 for q in z);guard=sum(1<<j for j,q in zip(U,z)if q==2);x.append((root,guard,not(root or guard)))
  x.append((True,0,False));rows.append(x)
 counts=[0]*n
 for A in product(*rows):
  U=0
  while True:
   V=U
   for i,(root,g,empty)in enumerate(A):
    if root or g&U:V|=1<<i
   if V==U:break
   U=V
  for w in range(1,n+1):
   if all(not A[i][2]for i in range(w)) and U&((1<<w)-1)!=(1<<w)-1:counts[w-1]+=1
 @lru_cache(None)
 def q(k,ne):return Fraction(2**(n-1-k)-ne,F-ne)
 @lru_cache(None)
 def full(a,b):
  return 1-sum(comb(a,i)*comb(b,j)*full(i,j)*q(i+j,1)**(a-i)*q(i+j,0)**(b-j)for i in range(a+1)for j in range(b+1)if(i,j)!=(a,b))
 for w in range(1,n+1):
  z=sum(comb(w,i)*comb(n-w,j)*full(i,j)*q(i+j,1)**(w-i)*q(i+j,0)**(n-w-j)for i in range(w)for j in range(n-w+1))*Fraction(F-1,F)**w
  assert z==Fraction(counts[w-1],F**n),(n,w,z,counts[w-1])
 print('PASS n',n,'all',F**n,'positive-row assignments and target weights')
