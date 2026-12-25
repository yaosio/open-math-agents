"""Independent exhaustive shortest-path replay on random small tasks."""
from rank_sat import bfs,BASE
import random
rng=random.Random(181);cases=0;routes=0;steps=0
def validate(n,A):
 global cases,routes,steps
 d,g,pa=bfs(n,A);cases+=1
 def en(u,j):
  e=2*j+1-(u>>j&1)
  return any(ee==e and(u>>(a//2)&1)==a%2 for a,ee in A)
 for target in d:
  path=[];g=target
  while g:
   u,a,e=pa[g];path.append((u,e//2));g=u
  path.reverse();last={};dep=[]
  for k,(u,j)in enumerate(path):
   necessary=[i for i in range(n)if i!=j and not en(u^(1<<i),j)]
   assert len(necessary)<=1
   dep.append(necessary[0]if necessary else -1)
   if j in last:assert j in dep[last[j]+1:k],(A,path,last,j)
   last[j]=k
  assert dep.count(-1)<=len(last)
  routes+=1;steps+=len(path)
for n in range(2,8):
 choices=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
 for _ in range(100):
  a={x for x in choices if rng.random()<rng.uniform(.03,.45)}
  validate(n,a)
validate(7,BASE)
print('Validated',cases,'tasks',routes,'shortest paths',steps,'steps')
