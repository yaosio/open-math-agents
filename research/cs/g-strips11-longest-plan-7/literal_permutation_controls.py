import itertools,subprocess,re
from collections import deque
for n in (2,3,4):
 N=1<<n;best=0;count=0
 for p in itertools.permutations(range(2*n)):
  if any(i==x for i,x in enumerate(p)):continue
  count+=1;q=deque([0]);D={0:0}
  while q:
   u=q.popleft()
   for a,e in enumerate(p):
    if (u>>(a//2)&1)!=a%2 or (u>>(e//2)&1)==e%2:continue
    v=u^(1<<(e//2))
    if v not in D:D[v]=D[u]+1;q.append(v)
  best=max(best,max(D.values()))
 for canon in (0,1):
  s=subprocess.check_output(['./literal_permutation_search',str(n),'999','0',str(canon)],text=True)
  m=re.search(r'DONE .* best (\d+) seconds',s);assert m and int(m[1])==best,(n,canon,s,best)
 print(n,count,'independent literal permutations exact max',best)
