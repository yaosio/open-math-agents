from projection_bound import add,below,solved
from functools import lru_cache
from itertools import combinations
import random
rng=random.Random(162657)
@lru_cache(None)
def wexact(P,C):
 B=below(P);n=len(P)
 if solved(P,2):
  r=next(i for i,b in enumerate(B) if b==0);return C[r]
 value=100
 for x,y in combinations(range(n),2):
  if (P[x]|B[x])>>y&1:continue
  v=wexact(add(P,x,y),C)+1
  if v>=value:continue
  value=min(value,max(v,wexact(add(P,y,x),C)+1))
 return value
count=equal=improved=0
for n in range(2,6):
 for _ in range(30):
  P=(0,)*n;order=list(range(n));rng.shuffle(order)
  for a,b in combinations(order,2):
   if rng.random()<0.3 and not(P[a]>>b&1):P=add(P,a,b)
  B=below(P);roots=[i for i in range(n) if not B[i]];C=tuple(rng.randrange(4) for _ in range(n))
  Q=sum(1<<(sum(b==1<<r for b in B)+C[r]) for r in roots)
  lb=len(roots)-2+(Q-1).bit_length()
  d=sum(1<<sum(b==1<<r for b in B) for r in roots)
  naive=len(roots)-2+(d-1).bit_length()+min(C[r] for r in roots)
  opt=wexact(P,C)
  assert naive<=lb<=opt,(P,C,naive,lb,opt)
  count+=1;equal+=lb==opt;improved+=lb>naive
print('weighted rank2 tests',count,'exact',equal,'better than min surcharge',improved,'cache',wexact.cache_info())
