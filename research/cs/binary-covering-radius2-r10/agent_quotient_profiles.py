from itertools import combinations,combinations_with_replacement
from collections import Counter
# The six labels form a cap with sum zero and all 15 pair differences.
# A seventh label is a sum of either complementary triple, wlog 0^1^2=3.
L=[0,1,2,4,8,15]; out=3
assert out==L[0]^L[1]^L[2]==L[3]^L[4]^L[5]
pairs=[[(i,j) for i,j in combinations(range(7),2) if (L+[out])[i]^(L+[out])[j]==g] for g in range(1,16)]
# Any permutation within complementary triples induced by affine automorphism.
# Check directly all 72 automorphisms via affine linear independence (six cap).
def triples(n):
 for a in range(n//3+1):
  for b in range(a,(n-a)//2+1):
   yield a,b,n-a-b
for m in range(1,5):
 results=[];best=1024;hist=Counter();count=0
 for p in range((50-m)//2+1):
  for X in triples(p):
   for Y in triples(50-m-p):
    if p==50-m-p and X>Y:continue
    N=X+Y+(m,); deficits=sum(max(0,64-sum(N[i]*N[j] for i,j in P)) for P in pairs)
    deficits+=max(0,63-sum(n*(n-1)//2 for n in N))
    best=min(best,deficits);hist[deficits]+=1;count+=1
    if deficits==0:results.append(N)
 print('outside',m,'profiles',count,'min unavoidable holes',best,'count feasible',len(results))
 for n in results[:50]:print(' ',n)
