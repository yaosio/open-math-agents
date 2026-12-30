from itertools import product,combinations,permutations
from pathlib import Path
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
E=[sum(1<<int(i) for i in l.split()[1:]) for l in Path('../scratch-cache/six-prefix-components.log').read_text().splitlines() if l.startswith('bad ')]
for H in [((0,0,0),),((0,0,0),(0,1,1)),((0,0,0),(1,1,1)),((0,0,0),(0,1,1),(1,0,1)),((0,0,0),(0,1,1),(0,2,2))]:
 h=len(H);U=[i for i,p in enumerate(P) if all(D(p,q)>=2 for q in H)];m=sum(1<<i for i in U)
 bad=[e for e in E if e&m==e];by={i:[e for e in bad if e>>i&1] for i in U}
 best=0;nodes=0;wit=0
 def dfs(s,r):
  global best,nodes,wit
  nodes+=1;n=s.bit_count()
  if n>best:best=n;wit=s
  while n+r.bit_count()>best:
   b=r&-r;r^=b;i=b.bit_length()-1;q=s|b
   if all(q&e!=e for e in by[i]):dfs(q,r)
 dfs(0,m)
 print('h',h,'U',len(U),'sixcap',h+best,'nodes',nodes,'witness',wit)
# Independent fixed-cardinality checks of one above maximum. The smallest
# forbidden sets are tested first; no branch-and-bound reuse.
 E2=sorted(bad,key=int.bit_count)
 test=0
 for q in combinations(U,best+1):
  test+=1;s=sum(1<<j for j in q)
  assert any(s&e==e for e in E2)
 print('independent fixed-cardinality excluded',test)
