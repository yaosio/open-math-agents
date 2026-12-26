"""Affine all-parameter constant buffer safety.

F's cut through a run moves copies of one symbol into its
successor (mod5). Every count and adjacent-pair inequality
is linear in cut position, so endpoints of the run suffice.
For each boundary and global translation, all inequalities
are affine on independent nonnegative pump parameters and
hold iff their constant and every slope are nonnegative.
"""
from itertools import product
from collections import Counter
from random import Random
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def nonneg(a):return min(a)>=0
def audit(S,z):
 d=len(S[0][2]);zero=(0,)*(d+1)
 if min(z)<0 or sum(z)!=5:return False
 H=[zero]*5;N=zero
 for a,l,P in S:H[a]=add(H[a],(l,)+P);N=add(N,(l,)+P)
 for i in range(len(S)+1):
  for q in range(5):
   C=[add(H[(a-q)%5],(z[a],)+(0,)*d)for a in range(5)]
   for a in range(5):
    if not nonneg(sub(N,C[a])):return False
    R=add(C[a],C[(a+1)%5])
    if not nonneg(sub(R,(2,)+(0,)*d)):return False
    if not nonneg(sub(add(N,(2,)+(0,)*d),R)):return False
  if i<len(S):
   a,l,P=S[i];H[a]=sub(H[a],(l,)+P);H[(a+1)%5]=add(H[(a+1)%5],(l,)+P)
 return True
def test():
 from attach_exceptions import phases
 R=Random(2237);C=Counter()
 for _ in range(4000):
  d=R.randrange(1,3);S=[(R.randrange(5),R.randrange(1,3),tuple(R.randrange(3)for i in range(d)))for _ in range(R.randrange(3,10))]
  z=[0]*5
  for i in range(5):z[R.randrange(5)]+=1
  if not audit(S,z):C['rejected']+=1;continue
  C['accepted']+=1
  for t in product(range(3),repeat=d):
   w=tuple(a for a,l,P in S for _ in range(l+sum(x*y for x,y in zip(P,t))));N=len(w)
   for u in phases(w):
    for q in range(5):
     H=[u.count((a-q)%5)+z[a]for a in range(5)]
     assert max(H)<=N and all(2<=H[a]+H[(a+1)%5]<=N+2 for a in range(5)),(S,z,t,u)
 print(C,flush=True)
if __name__=='__main__':test()
