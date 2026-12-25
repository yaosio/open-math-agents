from pathlib import Path
from itertools import combinations
from collections import deque
for seed in (802,803,804):
 p=Path(f'partial-profile-best-{seed}.rules')
 if not p.exists():continue
 R=[tuple(map(int,l.split()))for l in p.read_text().splitlines()];d={0:0};q=deque([0])
 while q:
  u=q.popleft()
  for a,e in R:
   if (u>>(a//2)&1)!=a%2:continue
   v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
   if v not in d:d[v]=d[u]+1;q.append(v)
 prof=[]
 for k in range(1,8):
  best=(-1,0,0)
  for S in combinations(range(7),k):
   m=sum(1<<i for i in S);D={}
   for u,x in d.items():D[u&m]=min(D.get(u&m,256),x)
   v,h=max((v,h)for h,v in D.items())
   best=max(best,(v,m,h))
  prof.append(best)
 print(seed,'goals',len(d),'profile',[a[0]for a in prof],'target witness',prof[seed-801])
