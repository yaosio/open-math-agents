from itertools import product,permutations
from collections import deque
def free(w,k):
 return all(a in w or ((a-1)%k in w and (a+1)%k in w and w.index((a-1)%k)<len(w)-1-w[::-1].index((a+1)%k))for a in range(k))
def donor(w,k):
 missing=set(range(k))-set(w)
 retained=set()
 for x in set(w):
  if (x+1)%k in missing:retained.add(w.index(x))
  if (x-1)%k in missing:retained.add(len(w)-1-w[::-1].index(x))
  if (x-1)%k not in missing and (x+1)%k not in missing:retained.add(w.index(x))
 if len(retained)<len(w):i=next(i for i in range(len(w))if i not in retained)
 else:
  assert k%2==0 and len(missing)==k//2
  x=next(x for x in set(w)if w.index((x-2)%k)<w.index(x))
  i=len(w)-1-w[::-1].index(x)
 return w[:i]+(min(missing),)+w[i+1:]
for k in range(3,7):
 # No full F quotient needed; this checks every raw free word at order k.
 W=0
 for w in product(range(k),repeat=k):
  if not free(w,k) or len(set(w))==k:continue
  v=donor(w,k);assert free(v,k) and len(set(v))==len(set(w))+1
  W+=1
 print(k,'non-surjective free words verified',W)
for k in range(3,10):
 root=tuple(range(k));seen={root};Q=deque([root])
 while Q:
  w=Q.popleft();p={x:i for i,x in enumerate(w)}
  for i,a in enumerate(w):
   if p[(a-1)%k]>=p[(a+1)%k]:continue
   for j,b in enumerate(w):
    if i==j:continue
    v=list(w);v[i],v[j]=v[j],v[i];v=tuple(v)
    if v not in seen:seen.add(v);Q.append(v)
 import math
 assert len(seen)==math.factorial(k),(k,len(seen))
 print(k,'permutations connected',len(seen),flush=True)
