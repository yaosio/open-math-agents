"""Exact local equivalence check for projected blocker count at unselected x.
By Hamming symmetry root x=0. Since all implications monotone except the
unique d1 guard, singleton and compatible-pair checks suffice for all sizes."""
import itertools as I
N=[w for w in I.product(range(3),repeat=7) if 1<=sum(q!=0 for q in w)<=2]
P=list(I.combinations(range(7),2))
S=[{i for i,x in enumerate(w) if x} for w in N]
M=[{j for j,p in enumerate(P) if s<=set(p)} for s in S]
assert len(N)==98
count=0
for k in range(3):
 for A in I.combinations(range(98),k):
  if any(sum(x!=y for x,y in zip(N[i],N[j]))<3 for i,j in I.combinations(A,2)):continue
  U=set().union(*(M[i] for i in A));assert sum(len(M[i]) for i in A)==len(U)
  yes=len(U)>=2
  for i in A:
   if len(S[i])==1:
    a=next(iter(S[i]));yes&=any(a not in P[j] for j in U)
  assert yes==(k>=2),(A,U)
  count+=1
print('all',count,'compatible zero/single/pair blocker configurations verified')
