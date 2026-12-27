# In aff dim 5, full-weight ANF top cubic dual of rank-two moment tensor is a single monomial.
# In d=4, top quadratic dual rank two also single monomial.
from itertools import combinations
from collections import Counter
for d,n in [(3,8),(4,8),(4,10),(5,10)]:
 N=1<<d
 masks=[sum(1<<x for x in range(N)if (x&m)==m)for m in range(N)if m.bit_count()<d-2]
 top=(1<<(d-2))-1
 f=sum(1<<x for x in range(N)if x&top==top)
 # All lower-degree ANF corrections. Gray walk.
 found=0;cap3=0;profiles=Counter()
 for i in range(1<<len(masks)):
  if i:f^=masks[(i&-i).bit_length()-1]
  if f.bit_count()!=n:continue
  found+=1
  points=[x for x in range(N)if f>>x&1]
  # Affine dimension must be d; if not, we already considered lower dim.
  rows={};o=points[0]
  for x in points:
   x^=o
   while x:
    j=x.bit_length()-1
    if j in rows:x^=rows[j]
    else:rows[j]=x;break
  if len(rows)!=d:continue
  m=Counter(a^b for a,b in combinations(points,2));mx=max(m.values())
  profiles[mx]+=1
  if mx<=3:cap3+=1
 print(d,n,'total weight',found,'full span by max multiplicity',dict(profiles),'cap3',cap3)
