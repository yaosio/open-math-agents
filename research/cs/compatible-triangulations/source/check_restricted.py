# Exact helper counterexamples to restricted universal construction families.
from functools import cmp_to_key
from itertools import combinations
from compat_sat import orient,hull,gp,sat_compat
H=[(0,0),(10,0),(0,10)]
P=H+[(1,1),(8,1),(1,8)]
Q=H+[(4,1),(5,4),(1,5)]
H2=[(0,0),(1000,0),(0,1000)]
P2=H2+[(181,249),(181,444),(490,99),(679,292)]
Q2=H2+[(504,263),(330,421),(371,334),(299,344)]
def in_tri(a,b,c,x):
 z=orient(a,b,c)
 return all(orient(u,v,x)*z>0 for u,v in [(a,b),(b,c),(c,a)])
def root_splits(P):
 H=P[:3];a=[]
 for p in P[3:]:
  r=tuple(sum(in_tri(p,H[(i+1)%3],H[(i+2)%3],q) for q in P[3:] if q!=p) for i in range(3))
  assert sum(r)==len(P)-4;a.append(r)
 return a
def fan_diags(P,i,rev=False):
 A=P[i];B=P[(i+1)%3];C=P[(i+2)%3]
 Z=[B]+sorted(P[3:],key=cmp_to_key(lambda p,q:-1 if orient(A,p,q)>0 else 1 if p!=q else 0))+[C]
 if rev:Z.reverse()
 r=set()
 for j,k in combinations(range(len(Z)),2):
  if k==j+1 or (j==0 and k==len(Z)-1):continue
  z=orient(Z[j],Z[k],A)
  if all(orient(Z[j],Z[k],Z[t])*z>0 for t in range(j+1,k)):r.add((j,k))
 return r
for X,Y in [(P,Q),(P2,Q2)]:
 assert gp(X) and gp(Y)
 a,b=root_splits(X),root_splits(Y)
 print('roots',len(X),a,b)
 assert set(tuple(sorted(r)) for r in a).isdisjoint(tuple(sorted(r)) for r in b)
 assert sat_compat(X,Y)[0] is True
print('hull counts after deleting one corner', [len(hull([x for i,x in enumerate(P) if i!=j])) for j in range(3)],
      [len(hull([x for i,x in enumerate(Q) if i!=j])) for j in range(3)])
A=[fan_diags(P2,i) for i in range(3)];B=[fan_diags(Q2,i,r) for i in range(3) for r in (False,True)]
print('fan P',A,'fan Q',B)
assert max(len(a&b) for a in A for b in B)<=2
print('All 18 fan choices fail; 3 diagonals needed. Full compatibility SAT controls passed.')
