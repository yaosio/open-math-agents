"""Independent exact upper E3<=1246 via small supported Fourier excesses."""
from itertools import product,combinations,combinations_with_replacement
from math import comb
K=lambda k,d:sum((-1)**i*2**(k-i)*comb(d,i)*comb(7-d,k-i) for i in range(k+1))
# F4+2(F2+F3+F7) =33726−27E3
coef=[sum(a*K(k,d) for a,k in [(1,4),(2,2),(2,3),(2,7)]) for d in (0,3,4,5,6,7)]
assert coef==[1544,-76,5,5,5,5]
assert (99*coef[0]+2*5*4950)//6==33726 and 2*(coef[1]-5)//6==-27
# Minimum cost per pair/triple support for each diagonal sum and edge count.
charge=[0,2,1]
D={}
for n in (2,3):
 E=list(combinations(range(n),2));S=[(1,)+x for x in product((1,2),repeat=n-1)]
 for t in range(3):
  for a in product(range(3),repeat=len(E)):
   k=sum(x!=0 for x in a);v=sum(charge[(t+sum(2*x*s[i]*s[j] for x,(i,j) in zip(a,E)))%3] for s in S)
   D[n,t,k]=min(D.get((n,t,k),999),v)
M={(n,t):min(v for (j,s,k),v in D.items() if j==n and s==t) for n in (2,3) for t in range(3)}
assert [M[2,t] for t in range(3)]==[0,1,2] and [M[3,t] for t in range(3)]==[0,2,1]
low=[]
for q in combinations_with_replacement(range(3),7):
 if not any(q):continue
 z=sum(M[2,sum(t)%3] for t in combinations(q,2))+sum(M[3,sum(t)%3] for t in combinations(q,3))
 if z<=28:low.append((q,z))
assert low==[((0,0,0,0,0,0,2),27),((2,2,2,2,2,2,2),21)],low
assert D[2,1,0]==4 and D[2,0,1]==3
assert D[3,0,1]==6 and min(D[3,0,k] for k in range(1,4))>=3
assert min(D[3,2,k] for k in range(3))>=4
# Q must vanish if F2+F3<=28 by the simple support-count case analysis in README.
# Then each bad pair/triple support costs>=6. With budget<=28 at most4 bad supports.
E=list(combinations(range(7),2));T=list(combinations(range(7),3));mask=[sum(1<<k for k,t in enumerate(T) if i in t and j in t) for i,j in E]
cover=[(0,0)]
for n in range(1,5):
 for c in combinations(mask,n):
  m=0
  for x in c:m|=x
  cover.append((n,m))
assert len(cover)==7547
mn=99
for p in combinations_with_replacement(range(3),7):
 bad=sum(1<<k for k,t in enumerate(T) if sum(p[i] for i in t)%3!=1)
 mn=min(mn,min(n+(bad&~m).bit_count() for n,m in cover))
assert mn==6,mn
assert (33726-2*29)//27==1246
print('VERIFIED Q low-budget cases, 7547 pair masks ×36 residue profiles; min bad supports',mn,'E3<=1246')
