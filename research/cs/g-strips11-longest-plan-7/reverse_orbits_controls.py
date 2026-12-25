import random
from collections import deque
r=random.Random(472)
def dist(n,A,s,g):
 d={s:0};q=deque([s])
 while q:
  u=q.popleft()
  if u==g:return d[u]
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
    if v not in d:d[v]=d[u]+1;q.append(v)
 return -1
def reverse(A,g):
 B=set()
 for p,e in A:
  # no-op actions have already been removed
  if p==e:continue
  pp=p^int(p//2==e//2);ee=e^1
  B.add((pp^(g>>(pp//2)&1),ee^(g>>(ee//2)&1)))
 return B
for n in range(2,8):
 for _ in range(120):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
  A=r.sample(U,r.randrange(1,len(U)+1));g=r.randrange(1,1<<n)
  B=reverse(A,g)
  assert dist(n,A,0,g)==dist(n,B,0,g)
print('Reverse-and-XOR distance controls: 720 random tasks all agree')
