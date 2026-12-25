from collections import deque
from pathlib import Path
A=[tuple(map(int,x.split()))for x in Path('edge39.rules').read_text().splitlines()]
n=6;g=7;D={0:0};q=deque([0])
while q:
 u=q.popleft()
 for p,e in A:
  if ((u>>(p//2))&1)!=p%2:continue
  v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
  if v not in D:D[v]=D[u]+1;q.append(v)
assert D[g]==39
print('Verified six-variable shortest distance:',D[g],'reachable states:',len(D))
