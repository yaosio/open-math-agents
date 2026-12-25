"""Exact activation closure of positive literals starting from all zero.
Condition all desired-effect rows are nonempty; subtract unreachable graphs
from short-repair failure upper bounds."""
from math import comb
from fractions import Fraction
from functools import lru_cache
F=730
@lru_cache(None)
def q(k,nonempty):
 assert k<=6
 return Fraction(2**(6-k)-nonempty,F-nonempty)
@lru_cache(None)
def full(a,b):
 s=Fraction(1)
 for i in range(a+1):
  for j in range(b+1):
   if i==a and j==b:continue
   k=i+j;s-=comb(a,i)*comb(b,j)*full(i,j)*q(k,1)**(a-i)*q(k,0)**(b-j)
 return s
for w in (1,3,5,7):
 z=Fraction(0);norm=Fraction(0)
 for i in range(w+1):
  for j in range(8-w):
   k=i+j
   p=comb(w,i)*comb(7-w,j)*full(i,j)
   if k<7:p*=q(k,1)**(w-i)*q(k,0)**(7-w-j)
   norm+=p
   if i<w:z+=p
 assert norm==1
 p=z*Fraction(729,730)**w
 print('weight',w,'exact all-target rows nonempty but some goal literal unreachable',float(p),p)
