import random,itertools,subprocess,re
from pathlib import Path
from collections import deque
r=random.Random(892)
def bfs(n,A):
 D={0:0};Q=deque([0])
 while Q:
  u=Q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)!=p%2:continue
   v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
   if v not in D:D[v]=D[u]+1;Q.append(v)
 return max(D.values())
def labels(groups,bad,which):
 for q in itertools.product(*[range(1<<len(G)) for G in groups]):
  if which=='in' and any(x==0 for x in q):continue
  if sum(x==0 or x==(1<<len(G))-1 for G,x in zip(groups,q))!=bad:continue
  yield sum(1<<G[j] for G,x in zip(groups,q) for j in range(len(G)) if x>>j&1)
for k in range(15):
 n=3;A=[(i,j)for i in range(n)for j in range(n)if i!=j]
 if k%2:A.append(r.choice(A));A.sort()
 out=[[j for j,(a,b)in enumerate(A)if a==i]for i in range(n)];inc=[[j for j,(a,b)in enumerate(A)if b==i]for i in range(n)]
 for mode in (1,2):
  best=0
  for p,e in itertools.product(labels(out,mode==1,'out'),labels(inc,mode==2,'in')):
   B=[(2*a+(p>>i&1),2*b+(e>>i&1))for i,(a,b)in enumerate(A)]
   best=max(best,bfs(n,B))
  Path('sign-oneunbalanced-control.rules').write_text(''.join(f'{2*a+r.randrange(2)} {2*b+r.randrange(2)}\n'for a,b in A))
  result=subprocess.check_output(['./sign_profile_topology_oneunbalanced','sign-oneunbalanced-control.rules','0','1','999','0','0','999999',str(n),str(mode)],text=True)
  m=re.search(r'DONE topologies 0 1 tested \d+ best (\d+)',result);assert m and int(m[1])==best,(mode,A,best,result)
print('Independent exhaustive one-unbalanced-profile controls 30 passed')
