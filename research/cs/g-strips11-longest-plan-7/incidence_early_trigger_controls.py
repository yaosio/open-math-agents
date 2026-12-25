"""Independent BFS controls for new general projected earliest-trigger bound."""
from incidence_early_trigger_bound import bound,connected_topologies,RANK3_CORE
from complement_incidence_topologies import bins
from collections import deque
import random
random.seed(11508)
NTEST=0;PATHS=0
for n in range(2,8):
 A=list(connected_topologies(n))
 for i in range(500):
  E=random.choice(A);B=bins(E);D=bound(E)
  rows=[set()for _ in range(2*n)]
  for b in B:
   for e in b:
    if random.randrange(6)==0:rows[e]={e^1}
    else:
     for j in range(n):
      if j==e//2:continue
      q=random.choice([None]+[p for p in b if p//2==j]); 
      if q is not None:rows[e].add(q)
  for s in random.sample(range(1<<n),min(4,1<<n)):
   d={s:0};q=deque([s])
   while q:
    u=q.popleft()
    for j in range(n):
     v=u^(1<<j);e=2*j+(v>>j&1)
     if v not in d and any((u>>(p//2)&1)==p%2 for p in rows[e]):
      d[v]=d[u]+1;q.append(v)
   assert max(d.values())<=D,(E,rows,s,max(d.values()),D)
   PATHS+=len(d)
  NTEST+=1
print('PASS',NTEST,'random subgraph/slice topology controls',PATHS,'exact BFS endpoint distances')
