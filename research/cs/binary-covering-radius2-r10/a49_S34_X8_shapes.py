"""Exhaustive X8 affine-basis normalization for S34 r8 branches."""
from itertools import combinations
from collections import Counter, defaultdict
from math import comb
import json
out=defaultdict(list)
for rank in range(3,8):
 X=(0,)+tuple(1<<i for i in range(rank))
 V=[x for x in range(1<<rank) if x not in X]
 for extra in combinations(V,7-rank):
  Y=X+extra;d=Counter(a^b for a,b in combinations(Y,2))
  if max(d.values())>2:continue
  repeats=sum(v==2 for v in d.values())
  # only 1-3 other >=4 sites, a plane needs all three. At most one physical plane (3 repeated directions).
  if repeats not in (0,3):continue
  out[rank].append((Y,repeats))
 print(rank,Counter(n for _,n in out[rank]))
json.dump(out,open('a49-S34-X8-shapes.json','w'))
