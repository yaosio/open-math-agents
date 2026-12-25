from pathlib import Path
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
import random,itertools,time,subprocess
rng=random.Random(621);t=time.monotonic();nn=0;yes=0
for n in (2,3,4):
 U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
 for i in range(40):
  A=rng.sample(U,rng.randrange(3,min(12,len(U))+1))
  L=rng.randrange(2,1<<n)
  f=Path('rulebudget-test.rules');f.write_text(''.join(f'{p} {e}\n'for p,e in A))
  best=0;cappedbest=0
  for j in range(len(A)+1):
   for B in itertools.combinations(A,j):
    F,g,_=bfs(n,B);best=max(best,F[g]);
    if len(B)<=8 and all(sum(e==ee for p,e in B)<=3 for ee in range(2*n)):cappedbest=max(cappedbest,F[g])
  for exe in ('edge_delete_combined','edge_delete_rulebudget'):
   p=subprocess.run(['./'+exe,str(n),str(L),str(f),'-1','0','0','','3','8'] if exe=='edge_delete_rulebudget' else ['./'+exe,str(n),str(L),str(f)],capture_output=True,text=True,check=True)
   assert ('FOUND' in p.stdout)==(best>=L) if exe=='edge_delete_combined' else ((not ('FOUND' in p.stdout) or best>=L) and (cappedbest<L or 'FOUND' in p.stdout)),(n,A,L,best,cappedbest,p.stdout)
   assert 'FOUND' in p.stdout or 'EXHAUSTED' in p.stdout
  nn+=1;yes+=best>=L
print('Exact independent template controls',nn,'positive',yes,'both implementations agree, seconds',time.monotonic()-t)
