import random,re
from collections import deque
B=[list(map(int,x.split(',')))for x in re.findall(r'\{([0-9,]+)\}',open('cube4_unconditional_caps.h').read())]
assert len(B)==256 and all(len(x)==16 for x in B)
rng=random.Random(380);count=0
for _ in range(500):
 A=[(p,e)for e in range(8)for p in range(8)if p!=e and rng.randrange(5)==0]
 G=[[]for _ in range(16)];uncond=0
 for e in range(8):
  good=True
  for u in range(16):
   if (u>>(e//2)&1)==e%2:continue
   if any(ee==e and (u>>(p//2)&1)==p%2 for p,ee in A):G[u].append(u^(1<<(e//2)))
   else:good=False
  if good:uncond|=1<<e
 for start in range(16):
  mask=0
  for e in range(8):
   if uncond>>e&1:mask|=1<<(e^(start>>(e//2)&1))
  d={start:0};q=deque([start])
  while q:
   u=q.popleft()
   for v in G[u]:
    if v not in d:d[v]=d[u]+1;q.append(v)
  for goal,l in d.items():assert l<=B[mask][start^goal],(A,start,goal,l,B[mask][start^goal]);count+=1
print('unconditional cap controls: 500 random graphs,',count,'reachable endpoint pairs, no underestimated distance')
