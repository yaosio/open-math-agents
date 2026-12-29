"""Independent parity-cycle enumeration using vertex 6 and direct subset tests."""
from itertools import combinations
T=list(combinations(range(7),3));idx={t:i for i,t in enumerate(T)}
basis=[sum(1<<idx[f] for f in combinations((*t,6),3)) for t in T if 6 not in t]
em=[sum(1<<i for i,t in enumerate(T) if set(e)<=set(t)) for e in combinations(range(7),2)]
x=0;bad=set()
for j in range(1,1<<len(basis)):
 x^=basis[(j&-j).bit_length()-1]
 k=x.bit_count()
 if k%4==2 and k<=14 and all((x&e).bit_count() in (0,2) for e in em):bad.add(x)
minimal=set()
for x in bad:
 ids=[i for i in range(35) if x>>i&1]
 if any(sum(1<<i for i in sub) in bad for k in [6,10] if k<len(ids) for sub in combinations(ids,k)):continue
 minimal.add(x)
claimed=set()
for line in open('/tmp/a373-odd-triangle-cycles.txt'):
 ts=[tuple(i for i in range(7) if int(v)>>i&1) for v in line.split()]
 claimed.add(sum(1<<idx[t] for t in ts))
assert claimed==minimal
print('Independent basis and subset enumeration:',len(bad),'odd cycles; exact agreement on',len(minimal),'minimal.')
