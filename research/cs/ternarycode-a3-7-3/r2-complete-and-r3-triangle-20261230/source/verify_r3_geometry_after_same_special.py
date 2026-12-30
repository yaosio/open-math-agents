"""Exact finite combinatorial consequence of the verified same-special
one-excess crossing obstruction and Astra crossing demand. No code search.
For R=3, 2 fives + one two impossible: two disjoint triples cover6; one
low cell can spoil at most3 of six high sections, but need >=2 in EACH.
If 3 fives, every degree-one nonexceptional axis supplies a completely
clean one-excess 34-section in its unique triple. Each triple <=1 such.
"""
from itertools import combinations
from collections import Counter
T=list(combinations(range(7),3));surv=[];stats=Counter()
for F in combinations(T,3):
 U=set().union(*map(set,F));
 if len(U)<6:continue
 for e in range(7):
  if set(range(7))-{e} - U:continue
  d=Counter(i for t in F for i in t);leaf={i for i in U if d[i]==1 and i!=e}
  if any(len(set(t)&leaf)>=2 for t in F):continue
  surv.append((F,e));stats[len(U),tuple(sorted(d.values()))]+=1
  assert len(U)==6 and e not in U and sorted(d.values())==[1,1,1,2,2,2]
  assert all(len(set(a)&set(b))==1 for a,b in combinations(F,2))
  assert all(sum(i in leaf for i in t)==1 for t in F)
print('R3 surviving labeled projection geometries',len(surv),'stats',stats)
assert len(surv)==840
# Three shared axes all must have matching symbols across their two fives:
# differing symbols give each q=1, hence at least one of those high symbols
# counts34; its section is clean and shares a triple with a degree-one clean
# section. Contradiction. Same symbol gives q=2, counts34 or35.
print('R=2 impossible; R=3 only triangle of three matching-symbol five fibers, six covered coordinates.')
