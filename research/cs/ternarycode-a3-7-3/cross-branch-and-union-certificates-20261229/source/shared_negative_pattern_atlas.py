"""Turn shared RUP-certified negative clauses into forbidden *compatible*
sets of actual ternary words under the normalized root/triangle context.
Discard ordinary distance conflicts, expand tail variables into permitted
omitted labels, remove fixed anchor ports and subsumed hyperedges."""
from itertools import combinations,product
from collections import Counter
import numpy as np,json,time
def canon(p,lo):
 def cv(x):return x if abs(x)<=729 else (1 if x>0 else -1)*(abs(x)-lo+730)
 return {tuple(sorted(cv(int(x)) for x in l.split()[:-1])) for l in open(p)}
h=canon('/tmp/a373-high-combined-rup.cnf',36826);l=canon('/tmp/a373-low-combined-rup.cnf',61293);common=h&l
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
anchor={0,324*3+1,270*3+2};assert all(D[a,b]>=3 for a,b in combinations(anchor,2))
compatible=[bool(np.all(D[i,list(anchor)]>=3)) if i not in anchor else True for i in range(2187)]
patterns=set();stats=Counter();t0=time.monotonic()
for C in common:
 if not all(x<0 for x in C):continue
 stats['negative clauses']+=1
 forced=set(anchor)|{abs(x)-730 for x in C if abs(x)>=730}
 if any(D[a,b]<3 for a,b in combinations(forced,2)):stats['ordinary incompatible']+=1;continue
 tails={abs(x)-1 for x in C if abs(x)<=729}-{w//3 for w in forced}
 groups=[]
 for q in sorted(tails):
  zz=[3*q+c for c in range(3) if all(D[3*q+c,w]>=3 for w in forced)]
  if not zz:break
  groups.append(zz)
 else:
  count=0
  def rec(k,S):
   global count
   if k==len(groups):
    count+=1;patterns.add(tuple(sorted(S-anchor)));return
   for w in groups[k]:
    if all(D[w,v]>=3 for v in S):rec(k+1,S|{w})
  rec(0,forced)
  if count:stats['nontrivial clauses']+=1;stats['compatible expansions']+=count
  else:stats['ordinary incompatible']+=1
  continue
 stats['ordinary incompatible']+=1
assert () not in patterns
keep=set()
for q in sorted(patterns,key=lambda q:(len(q),q)):
 if any(s in keep for k in range(1,len(q)) for s in combinations(q,k)):continue
 keep.add(q)
print('shared',len(common),'classification',dict(stats),'raw distinct',len(patterns),'minimal compatible hyperedges',len(keep),'sizes',dict(sorted(Counter(map(len,keep)).items())), 'sec',time.monotonic()-t0,flush=True)
json.dump(sorted(keep,key=lambda q:(len(q),q)),open('/tmp/a373-shared-negative-word-atlas.json','w'))
# independently validate every hyperedge is locally compatible with fixed anchors
for q in keep:assert all(D[a,b]>=3 for a,b in combinations(set(q)|anchor,2))
