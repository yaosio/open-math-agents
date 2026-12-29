"""Remove duplicate and strictly subsumed short CNF clauses for solver input.
Original independently verified RUP chains remain preserved as proof history.
"""
from itertools import combinations
from collections import Counter
import sys,time
p,out=sys.argv[1:3];t=time.monotonic();raw=[tuple(sorted(set(map(int,l.split()[:-1])))) for l in open(p) if l.strip()];S=set(raw);keep=set();removed=Counter()
for c in sorted(S,key=lambda c:(len(c),c)):
 if any(tuple(x) in keep for k in range(1,len(c)) for x in combinations(c,k)):
  removed[len(c)]+=1;continue
 keep.add(c)
with open(out,'w') as f:
 for c in raw:
  if c in keep:f.write(' '.join(map(str,c))+' 0\n');keep.remove(c)
print('raw',len(raw),'unique',len(S),'duplicates',len(raw)-len(S),'strictly subsumed',sum(removed.values()),'remaining',len(raw)-(len(raw)-len(S))-sum(removed.values()),'bylen',dict(removed),'secs',time.monotonic()-t)
