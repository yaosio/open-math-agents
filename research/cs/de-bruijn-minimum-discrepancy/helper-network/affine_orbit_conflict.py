"""Sound symbolic collision audit for affine twisted-difference
orbits. With residue-split pumps, every prescribed color is a
constant mod5. Two affine orbits can coincide only if their fixed
nonzero-difference cycles agree and matching intervening zero
run lengths satisfy a finite linear system. Prove disjointness
by exact integer congruences and exact rational cone feasibility;
a rational feasible system is conservatively POSSIBLE, not a
claim of integer collision. Full-rank solutions are checked
for integrality as well."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from functools import reduce,lru_cache
from collections import defaultdict

def merged(S):
 out=[]
 for a,l,P in S:
  if out and out[-1][0]==a:
   x,b,Q=out.pop();out.append((x,b+l,tuple(u+v for u,v in zip(P,Q))))
  else:out.append((a,l,tuple(P)))
 return tuple(out)
def add(A,B):return tuple(a+b for a,b in zip(A,B))
@lru_cache(maxsize=200000)
def _signature_cached(S):
 S=merged(S);D=[];Z=[];dim=len(S[0][2]);zero=(0,)*dim
 for i,(x,l,P)in enumerate(S):
  d=(S[i-1][0]-x-(i==0))%5
  if d:D.append(d);Z.append((l-1,)+P)
  else:
   # Zero boundary adds one extra zero plus l-1 internal zeros.
   if Z:Z[-1]=add(Z[-1],(l,)+P)
   else:prefix=(l,)+P
 if (S[-1][0]-S[0][0]-1)%5==0:
  Z[-1]=add(Z[-1],prefix)
 assert sum(D)%5==4
 # Return every minimal nonzero sequence rotation; if periodic,
 # distinct rotations can have different zero-run templates.
 D=tuple(D);Z=tuple(Z)
 K=min(D[i:]+D[:i]for i in range(len(D)))
 return K,tuple(Z[i:]+Z[:i]for i in range(len(D))if D[i:]+D[:i]==K)
def _immutable(S):
 if isinstance(S,tuple)and S and isinstance(S[0],tuple)and isinstance(S[0][2],tuple):return S
 return tuple((a,l,tuple(P))for a,l,P in S)
def signature(S):return _signature_cached(_immutable(S))
@lru_cache(maxsize=200000)
def _gap_cached(S):
 g=sum((a-1)*l for a,l,P in S)
 assert all(sum((a-1)*P[i]for a,l,P in S)%5==0 for i in range(len(S[0][2])))
 return g%5
def gap(S):return _gap_cached(_immutable(S))
def rref(A,b):
 M=[[Fraction(x)for x in row]+[Fraction(y)]for row,y in zip(A,b)]
 d=len(A[0]) if A else 0;r=0;p=[]
 for j in range(d):
  k=next((k for k in range(r,len(M))if M[k][j]),None)
  if k is None:continue
  M[r],M[k]=M[k],M[r];q=M[r][j];M[r]=[x/q for x in M[r]]
  for k in range(len(M)):
   if k!=r:
    q=M[k][j]
    if q:M[k]=[x-q*y for x,y in zip(M[k],M[r])]
  p.append(j);r+=1
  if r==len(M):break
 if any(row[-1] and not any(row[:-1])for row in M):return None,None
 return M[:r],p
def exact_unique(A,b):
 M,p=rref(A,b)
 if M is None:return False
 d=len(A[0])if A else 0
 if len(p)!=d:return None
 return all(row[-1]>=0 and row[-1].denominator==1 for row in M)
@lru_cache(maxsize=150000)
def possible(A,b):
 if not A:return True
 A0=[];b0=[]
 for C,t in zip(A,b):
  if not any(C):
   if t:return False
   continue
  g=reduce(gcd,C,0)
  if t%g:return False
  if (min(C)>=0 and t<0)or(max(C)<=0 and t>0):return False
  A0.append(C);b0.append(t)
 if not A0:return True
 M,p=rref(A0,b0)
 if M is None:return False
 d=len(A0[0]);r=len(p)
 if r==d:return all(row[-1]>=0 and row[-1].denominator==1 for row in M)
 # Exact rational nonnegative cone: some solution uses at most r
 # linearly independent columns. Check all r-column bases.
 for J in combinations(range(d),r):
  T=[[row[j]for j in J]for row in M];v=[row[-1]for row in M]
  X,Q=rref(T,v)
  if X is None or len(Q)!=r:continue
  if all(row[-1]>=0 for row in X):return True
 return False

def may_collide(S,T):
 a,A=signature(S);b,B=signature(T)
 if a!=b:return False
 for U in A:
  for V in B:
   R=tuple(tuple(x[1:])+tuple(-v for v in y[1:])for x,y in zip(U,V));t=tuple(y[0]-x[0]for x,y in zip(U,V))
   if possible(R,t):return True
 return False
class Palette:
 def __init__(self):self.index=defaultdict(list)
 def conflict(self,S):
  K,_=signature(S);g=gap(S)
  return next((T for h,T in self.index[K]if h!=g and may_collide(S,T)),None)
 def add(self,S):
  if self.conflict(S)is not None:return False
  K,_=signature(S);self.index[K].append((gap(S),S));return True
def expand(S,t):return tuple(a for a,l,P in S for _ in range(l+sum(x*y for x,y in zip(P,t))))
def test():
 from attach_exceptions import key
 from random import Random
 from itertools import product
 R=Random(423);C=defaultdict(int)
 for i in range(3000):
  d=R.randrange(1,3);T=tuple((R.randrange(5),R.randrange(1,4),tuple(R.randrange(3)for _ in range(d)))for _ in range(R.randrange(3,8)))
  if i%2:
   # Rotate base at segment boundary with twist, then translate.
   j=R.randrange(len(T));q=R.randrange(5)
   S=tuple(((a+q)%5,l,P)for a,l,P in T[j:])+tuple(((a+q+1)%5,l,P)for a,l,P in T[:j])
   assert may_collide(S,T)
  else:
   S=tuple((R.randrange(5),R.randrange(1,4),tuple(R.randrange(3)for _ in range(d)))for _ in range(R.randrange(3,8)))
  ok=may_collide(S,T)
  if not ok:
   A={key(expand(S,p))for p in product(range(3),repeat=d)}
   B={key(expand(T,p))for p in product(range(3),repeat=d)}
   assert not A&B,(S,T)
  C[ok]+=1
 print(dict(C),flush=True)
if __name__=='__main__':test()
