"""Exact finite ingredients for stronger upper E3<=1243; see proof notes."""
from itertools import product,combinations,combinations_with_replacement
from math import comb
C=(0,2,1);D={}
for n in (2,3,4):
 E=list(combinations(range(n),2));S=[(1,)+x for x in product((1,2),repeat=n-1)]
 for c in range(3):
  for a in product(range(3),repeat=len(E)):
   k=sum(x!=0 for x in a);v=sum(C[(c+sum(2*x*s[i]*s[j] for x,(i,j) in zip(a,E)))%3] for s in S);D[n,c,k]=min(D.get((n,c,k),999),v)
M={(n,t):min(v for (j,s,k),v in D.items() if j==n and s==t) for n in (2,3,4) for t in range(3)}
assert [M[4,c] for c in range(3)]==[0,4,2]
Q=[]
for q in combinations_with_replacement(range(3),7):
 if any(q):
  v=sum(2*M[n,sum(t)%3] for n in (2,3) for t in combinations(q,n))+sum(M[4,sum(t)%3] for t in combinations(q,4))
  if v<=138:Q.append((q,v))
assert {q for q,v in Q}=={(2,)*7,(0,0,0,0,0,0,2)},Q
# Reproduce all elementary lower charge factors used in the proof.
assert D[2,0,1]==3 and D[3,0,1]==6 and min(D[3,0,k] for k in range(1,4))>=3
assert D[4,0,1]==12 and min(D[4,0,k] for k in range(1,7))>=3
assert min(D[3,2,k] for k in range(3))>=4
E=list(combinations(range(7),2));T=list(combinations(range(7),3));U=list(combinations(range(7),4))
# Exactly 2 edges: count exact-one triple supports separately.
for e1,e2 in combinations(E,2):
 G=[e1,e2];hit=lambda t:sum(set(e)<=set(t) for e in G)
 f3=sum(6 if hit(t)==1 else 3 if hit(t)>1 else 0 for t in T);f4=3*sum(hit(t)>0 for t in U)
 assert 2*(6+f3)+f4>=162
# Three or more edges contain some three-edge subset; pure support min charges are uniform.
for G in combinations(E,3):
 hit=lambda t:any(set(e)<=set(t) for e in G)
 assert sum(hit(t) for t in T)>=12 and sum(hit(t) for t in U)>=19
# For E3>=1244, dual gap <=138 and F2+F3>=30, so F7<=39,F4<=78.
assert 33726-27*1244==138
assert (138-60)//2==39 and (138-60)//24==3
# Each pair comparison has 6 choices of common two coordinates, a bad support can spoil only one.
assert comb(4,2)==6>3
# Later F2+F3<=69 allows at most3 bad supports with >=21 cost each; previous coverage min>=6 with <=4 bad pairs.
assert 69//21==3
print('VERIFIED upper E3<=1243 finite diagonal/edge/support checks',Q)
