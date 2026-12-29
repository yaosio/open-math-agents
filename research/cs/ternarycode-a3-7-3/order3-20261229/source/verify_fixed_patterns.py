"""Independent orbit-BFS verification using generators, no canonical search."""
from itertools import combinations,product
from collections import deque
# a fixed word x=9*a+3*b+c. maps generate independent S3s and transpose.
G=[]
for k in range(3):
 for t in (0,1):
  g=[]
  for x in range(27):
   a=[x//9,x//3%3,x%3]
   if a[k] in (t,t+1):a[k]=2*t+1-a[k]
   g.append(9*a[0]+3*a[1]+a[2])
  G.append(g)
G.append([9*(x//3%3)+3*(x//9)+x%3 for x in range(27)])
for f in (1,4,7):
 raw={tuple(3*i+c for i,c in zip(s,v)) for s in combinations(range(9),f) for v in product(range(3),repeat=f)}
 count=len(raw); reps={tuple(map(int,x.split())) for x in open(f'/tmp/a373-fixed-{f}.txt')};assert reps<=raw
 n=0
 while raw:
  r=raw.pop();q=deque([r]);orb={r}
  while q:
   x=q.popleft()
   for g in G:
    y=tuple(sorted(g[i] for i in x))
    if y not in orb:orb.add(y);q.append(y)
  raw.difference_update(orb); assert len(reps&orb)==1;n+=1
 assert n==len(reps);print(f,'raw',count,'classes',n,'reduction',round(count/n,3),flush=True)
