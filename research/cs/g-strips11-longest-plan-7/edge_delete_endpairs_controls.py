from collections import deque
def bfs(n,acts):
 d={0:0};q=deque([0])
 while q:
  s=q.popleft()
  for p,e in acts:
   if (s>>(p//2)&1)==p%2:
    v=(s&~(1<<(e//2)))|((e%2)<<(e//2))
    if v not in d:d[v]=d[s]+1;q.append(v)
 return d,max(d,key=d.get),None
from itertools import combinations
from pathlib import Path
import random,subprocess
r=random.Random(460)
count=0
for n in (2,3,4):
 for _ in range(16):
  rules=r.sample([(p,e) for p in range(2*n) for e in range(2*n) if p!=e], r.randrange(4,10))
  L=r.randrange(3,1<<n) if n>2 else 3
  f=Path('endpair-test.rules');f.write_text(''.join(f'{p} {e}\n' for p,e in rules))
  best=max(max(bfs(n,B)[0].values()) for k in range(len(rules)+1) for B in combinations(rules,k))
  yes=False
  for g in range(1,1<<n):
   if g.bit_count()%2!=L%2:continue
   for i in range(n):
    for j in range(n):
     o=subprocess.check_output(['./edge_delete_endpairs',str(n),str(L),str(f),str(g),str(i),str(j),'0','0'],text=True)
     if 'FOUND' in o:yes=True;break
     assert 'EXHAUSTED' in o,o
    if yes:break
   if yes:break
  assert yes==(best>=L),(n,rules,L,best,yes)
  count+=1
print('Endpoint-pair exact template controls:',count,'all match independent enumeration')
