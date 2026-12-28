#!/usr/bin/env python3
from itertools import permutations,product
import json
from pathlib import Path
P=json.load(open('results/n12_yflat3_profiles.json'))
G=[]
for a,b,c in product(range(1,8),repeat=3):
 if len({0,a,b,c,a^b,a^c,b^c,a^b^c})<8:continue
 for d in range(8):G.append(tuple(d^((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)) for x in range(8)))
assert len(G)==1344
n=0
with open('results/n12_yflat3_orbits.txt','w')as f:
 for s,X,Y,E in P:
  seen=set(permutations(s));m=len(seen)
  reps=0
  while seen:
   t=min(seen);seen.difference_update(tuple(t[g] for g in p)for p in G);reps+=1
   f.write(' '.join(map(str,t))+' '+str(X)+'\n')
  n+=reps
print('125 profiles, affine orbits',n)
