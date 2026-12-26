"""Exact multi-parameter certificate audit of affine run families.

Each segment is (symbol, base, slope_tuple), parameters t_i>=0.
The growth parameters are independent; choose balanced pumps
if a source-mean equality must hold for all assignments.
The only numerical condition on a candidate normalized rare
repair is one affine equation A(t)=A, where the hidden head A
has one of finitely many values. Gap consistency is a modular
linear condition. Split by zero/nonzero parameters to know
which segments (notably the tail fragment of the rare-head
run) are empty. Test the modular condition exactly.
"""
from itertools import product
from math import gcd
from functools import reduce,lru_cache
from attach_exceptions import free,word_source,phases
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,k):return tuple(x*k for x in a)
@lru_cache(None)
def nonneg_equation(C,b):
 C=tuple(x for x in C if x)
 if not C:return b==0
 if min(C)<0<max(C):return b%reduce(gcd,C)==0
 if max(C)<0:return nonneg_equation(tuple(-x for x in C),-b)
 if b<0:return False
 G=reduce(gcd,C)
 if b%G:return False
 b//=G;C=tuple(x//G for x in C)
 # One-sign coefficients: ordinary exact coin reachability.
 S=1
 for j in range(1,b+1):
  if any(j>=x and S>>(j-x)&1 for x in C):S|=1<<j
 return bool(S>>b&1)
def bad_residue(C,b,d0,D):
 """Exists t>=0 with dot(C,t)=b and d0+dot(D,t) nonzero mod5."""
 if not C:return b==0 and d0%5!=0
 # A cheap sufficient shortcut: compare the equalities mod5.
 if d0%5==0 and not any(x%5 for x in D):return False
 for r in product(range(5),repeat=len(C)):
  if (d0+dot(D,r))%5==0:continue
  v=b-dot(C,r)
  if v%5:continue
  if nonneg_equation(tuple(C),v//5):return True
 return False
def audit(S):
 d=len(S[0][2]);assert all(a>=1 and len(B)==d and min(B,default=0)>=0 for x,a,B in S)
 for flags in product((0,1),repeat=d):
  idx=[i for i,f in enumerate(flags)if f];zero=(0,)*len(idx)
  seg=[(x,a+dot(B,flags),tuple(B[i]for i in idx))for x,a,B in S]
  total0=sum(a for x,a,B in seg);total=sumcol((B for x,a,B in seg),zero)
  assert free(tuple(x for x,a,B in seg))
  r0=0;r=zero
  for i,(x,a,B)in enumerate(seg):
   r0+=a;r=add(r,B);cut0=r0-1;cut=r
   tail=seg[i+1:]+[((y+1)%5,c,C)for y,c,C in seg[:i]]+[((x+1)%5,a-1,B)]
   # All positive variables were shifted to >=1. So a=0
   # can now occur only when every slope is zero.
   assert all(c>0 or not any(C)for y,c,C in tail)
   tail=[(y,c,C)for y,c,C in tail if c]
   if any(y==x for y,c,C in tail):continue
   if not free((x,)+tuple(y for y,c,C in tail)):continue
   for q in range(5):
    h=(x+q)%5
    for I in (-1,0):
     lift={y%5:y for y in range(I,I+4)}
     if any((y+q)%5 not in lift for y,c,C in tail):continue
     T=[(lift[(y+q)%5],c,C)for y,c,C in tail]
     A0=total0-sum(y*c for y,c,C in T)
     Ac=add(total,mul(sumcol((mul(C,y)for y,c,C in T),zero),-1))
     D0=cut0+q*total0;D=add(cut,mul(total,q))
     for A in range(I,I+4):
      if A%5==h:continue
      W=(A,)+tuple(y for y,c,C in T)
      if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
      if free(tuple(y%5 for y in W)):continue
      if bad_residue(Ac,A-A0,D0,D):
       return False,(flags,i,q,I,A,Ac,A-A0,D0,D)
 return True,None
def sumcol(xs,zero):
 s=zero
 for x in xs:s=add(s,x)
 return s
def actual(S,t):return tuple(x for x,a,B in S for _ in range(a+dot(B,t)))
def test():
 from random import Random
 from collections import Counter
 R=Random(1437);C=Counter()
 for _ in range(1000):
  d=R.randrange(1,4)
  S=[(R.randrange(5),R.randrange(1,3),tuple(R.randrange(2)for _ in range(d)))for _ in range(R.randrange(4,10))]
  if not free(actual(S,(0,)*d)):continue
  ok,why=audit(S);C['accepted' if ok else 'rejected']+=1
  if ok:
   for t in product(range(3),repeat=d):
    w=actual(S,t);g=(sum(w)-len(w))%5
    for u in phases(w):
     if u[0]in u[1:]:continue
     for q in range(5):
      v=tuple((a+q)%5 for a in u)
      if word_source(v)is not None:assert (sum(v)-len(v))%5==g,(S,t,u,q)
 print(C,flush=True)
if __name__=='__main__':test()
