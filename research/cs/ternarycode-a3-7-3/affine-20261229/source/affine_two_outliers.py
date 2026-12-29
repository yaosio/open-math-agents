"""If 100-code contains 98 words in a support-six affine hyperplane, both outliers must share free-coordinate symbol, and section there has zero-sum6 size32. Use exact known unique optimal zero-sum5 code from Brouwer et al. 1998 Lemma 5.2(ii) to bound its 11-word subsections."""
from itertools import product,permutations,combinations
from collections import Counter
W=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(W)};D=lambda a,b:sum(x!=y for x,y in zip(a,b));C={(0,)*5}
for p in ((0,1,2,2,1),(0,2,1,1,2)):
 for j in range(5):C.add(p[j:]+p[:j])
assert len(C)==11 and min(D(a,b) for a,b in combinations(C,2))>=3 and all(sum(w)%3==0 for w in C)
perms={tuple(sorted(tuple(w[i] for i in p) for w in C)) for p in permutations(range(5))};T={s:[w for w in W if sum(w)%3==s] for s in range(3)};L={}
for s in range(3):
 L[s]=sorted({sum(1<<ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in E) for E in perms for t in T[s]})
print('unique optimal 11-code permutations',len(perms),'images in each coset',[len(L[s]) for s in range(3)],flush=True)
Z=[]
for a in range(4):
 for b in range(7-a):
  c=6-a-b
  if (b+2*c)%3!=1:Z.append((0,)*a+(1,)*b+(2,)*c)
for z in Z:
 rows=[]
 for i in range(6):
  R=[]
  for a in range(3):
   p=0
   for j,w in enumerate(W):
    x=w[:i]+(a,)+w[i:]
    if D(x,(0,)*6)>=3 and D(x,z)>=3 and sum(x)%3==1:p|=1<<j
   R.append(sum(q&~p==0 for q in L[(1-a)%3]))
  rows.append(R)
 print('z',''.join(map(str,z)),'counts',rows,'excluded?',any(sum(n>0 for n in q)<2 for q in rows),flush=True)
