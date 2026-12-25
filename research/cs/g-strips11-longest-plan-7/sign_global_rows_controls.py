import itertools,random,re,subprocess
from collections import deque
from sign_global_rows import write
r=random.Random(8172)
def check(A,n):
 N=1<<n;m=len(A);graphs={}
 for src in itertools.product(range(2),repeat=m):
  if any(len({src[j]for j,(a,b)in enumerate(A)if a==i})<2 for i in range(n)):continue
  for dst in itertools.product(range(2),repeat=m):
   if any(len({dst[j]for j,(a,b)in enumerate(A)if b==i})<2 for i in range(n)):continue
   rows=[0]*(2*n)
   for u in range(N):
    for j,(a,b)in enumerate(A):
     if (u>>a&1)==src[j] and (u>>b&1)!=dst[j]:rows[2*b+dst[j]]|=1<<u
   graph=tuple(rows)
   if graph in graphs:continue
   q=deque([0]);D={0:0}
   while q:
    u=q.popleft()
    for e,mask in enumerate(rows):
     if mask>>u&1:
      v=u^(1<<(e//2))
      if v not in D:D[v]=D[u]+1;q.append(v)
   graphs[graph]=max(D.values())
 c=write(A,n,'sign-global-row-control.table')
 assert c==len(graphs),(A,c,len(graphs))
 best=0
 for a,b in zip([0,c//3,2*c//3],[c//3,2*c//3,c]):
  z=subprocess.check_output(['./sign_global_rows','sign-global-row-control.table',str(a),str(b),'999'],text=True)
  m=re.search(r'DONE unique graphs (\d+) range \d+ \d+ best (\d+)',z)
  assert m and int(m[1])==b-a,(A,z)
  best=max(best,int(m[2]))
 assert best==max(graphs.values()),(A,best,max(graphs.values()))
for k in range(12):
 n=3;A=[(i,j)for i in range(n)for j in range(n)if i!=j]
 if k%2:A.append(r.choice(A));A.sort()
 check(A,n)
print('12 independent distinct-transition graph counts, rank partitions and exact maxima matched')
