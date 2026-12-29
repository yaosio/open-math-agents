"""General signed-triple subset inequality; verify low classification."""
from itertools import combinations_with_replacement,product
import json
p=[a+(b,) for a,b in product(combinations_with_replacement((1,2,3),6),range(4))]
core={tuple(k for _,k in x['core']) for x in json.load(open('/tmp/a373-low-sign-core-verified.json')) if x['verified']}
old={q for q in p if q[:6].count(1)>=3 or (1 in q[:6] and q[6]==0) or q in core}
new={q for q in p if 48-sum(q)>34}
assert len(old)==59 and len(new-old)==5 and len(old|new)==64
print('64 impossible; five new by majority inequality', sorted(new-old))
# Independently verify all 48 local witnesses from incremental solver:
F=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3]
from itertools import combinations
sat=set()
for l in open('/tmp/a373-low-sign-core-solver.log'):
 s=l.split()
 if len(s)<2 or s[1]!='SAT':continue
 j=int(s[0]);Q=[F[int(x)-1] for x in s[2:]]
 assert len(Q)==16 and len(set(Q))==16
 assert all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in combinations(Q,2))
 assert [sum(w[i]!=0 for w in Q) for i in range(7)]==[7]*6+[6]
 assert tuple(sum(w[i]==2 for w in Q) for i in range(7))==p[j]
 sat.add(p[j])
assert len(sat)==48 and not sat&(old|new) and sat|old|new==set(p)
print('ALL 112 CLASSIFIED; 48 independently checked local witnesses')
