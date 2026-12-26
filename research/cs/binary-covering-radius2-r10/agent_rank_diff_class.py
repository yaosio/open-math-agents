from itertools import combinations
from collections import Counter
for r in range(4,7):
 base=[1<<i for i in range(r)]
 h=Counter()
 for ext in combinations([v for v in range(1,1<<r) if v not in base],7-r):
  A=[0]+base+list(ext);h[len({a^b for a,b in combinations(A,2)})]+=1
 print(r,sorted(h.items()))
