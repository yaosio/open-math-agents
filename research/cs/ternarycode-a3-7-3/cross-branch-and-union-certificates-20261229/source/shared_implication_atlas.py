"""Characterize shared branch RUP clauses after removing implications
already forced by local Hamming compatibility, one label per tail and
fixed root/triangle. For each locally possible violation, expand negative
tails to compatible full-word antecedents and positive tails to disjunctions.
Every returned implication is necessary in either normalized branch."""
from itertools import product,combinations
from collections import Counter
import numpy as np,json,time
def canon(p,lo):
 def cv(x):return x if abs(x)<=729 else (1 if x>0 else -1)*(abs(x)-lo+730)
 return {tuple(sorted(cv(int(x)) for x in l.split()[:-1])) for l in open(p)}
h=canon('/tmp/a373-high-combined-rup.cnf',36826);l=canon('/tmp/a373-low-combined-rup.cnf',61293);common=h&l
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
anchor={0,324*3+1,270*3+2};A=set();stats=Counter();t0=time.monotonic()
for C in common:
 forced=set(anchor)|{abs(x)-730 for x in C if x<0 and abs(x)>=730}
 banned={x-730 for x in C if x>=730}
 bt={x-1 for x in C if 0<x<=729}
 if any(w in banned or w//3 in bt for w in forced) or any(D[a,b]<3 for a,b in combinations(forced,2)):
  stats['locally implied']+=1;continue
 tails={abs(x)-1 for x in C if -729<=x<0}-{w//3 for w in forced}
 if tails&bt:stats['locally implied']+=1;continue
 groups=[]
 for q in sorted(tails):
  zz=[3*q+c for c in range(3) if 3*q+c not in banned and all(D[3*q+c,w]>=3 for w in forced)]
  if not zz:break
  groups.append(zz)
 else:
  count=0
  # Positive words/tails may be impossible given antecedent; erase those terms.
  rhs=banned|{3*t+c for t in bt for c in range(3)}
  def rec(k,S):
   global count
   if k==len(groups):
    count+=1;con=tuple(sorted(w for w in rhs if all(D[w,v]>=3 for v in S)));A.add((tuple(sorted(S-anchor)),con));return
   for w in groups[k]:
    if all(D[w,v]>=3 for v in S):rec(k+1,S|{w})
  rec(0,forced)
  if count:stats['nontrivial']+=1;stats['compatible expansions']+=count
  else:stats['locally implied']+=1
  continue
 stats['locally implied']+=1
print('shared',len(common),'status',dict(stats),'raw distinct',len(A),'sizes',dict(sorted(Counter((len(q),len(r)) for q,r in A).items())),'sec',time.monotonic()-t0,flush=True)
# Remove implications that are weakened versions of another:
# A=>B subsumes C=>D if A subset C and B subset D.
keep=set();by={}
for q,r in sorted(A,key=lambda z:(len(z[0]),len(z[1]),z)):
 if any(set(b)<=set(r) for k in range(len(q)+1) for a in combinations(q,k) for b in by.get(a,[])):continue
 keep.add((q,r));by.setdefault(q,[]).append(r)
print('minimal distinct',len(keep),'sizes',dict(sorted(Counter((len(q),len(r)) for q,r in keep).items())),flush=True)
print('unconditional', [([''.join(map(str,F[w])) for w in q],[''.join(map(str,F[w])) for w in r]) for q,r in keep if not q],flush=True)
json.dump(sorted(keep),open('/tmp/a373-shared-implication-atlas.json','w'))
