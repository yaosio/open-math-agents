"""Independent transition-BFS controls for topology terminal envelope and
literal occurrence cap. Random canonical graph on each selected rank3
partition; recompute its actual weak bins (may split) to avoid assumptions.
"""
import itertools,random,collections
from incidence_goal_envelope import envelope,read,M
random.seed(9827);n=7
def controls(rows,B,Renv,ss):
 assigned={e:i for i,b in enumerate(B)for e in b}
 uncond=sum(1<<i for i,b in enumerate(B)if any(rows[e]=={e^1} for e in b))
 reach=[set()for _ in range(14)]
 for e,q in enumerate(rows):
  if q!={e^1}:
   for p in q:reach[p].add(e)
 for p in range(14):
  for r in range(14):
   if p in reach[r]:reach[r]|=reach[p]
 paths=allused=0
 for start in ss:
  q=collections.deque([start]);d={start:0};parent={}
  while q:
   u=q.popleft()
   for i in range(n):
    v=u^(1<<i);e=2*i+(v>>i&1)
    if v in d or not any((u>>(p//2)&1)==p%2 for p in rows[e]):continue
    d[v]=d[u]+1;parent[v]=(u,e);q.append(v)
  for g,l in d.items():
   assert l<=Renv[uncond][g],(rows,B,start,g,l,Renv[uncond][g])
   used=collections.Counter();v=g
   while v!=start:
    v,e=parent[v];used[e]+=1
   term={2*i+(g>>i&1) for i in range(n)}
   C=[0]*14
   for e in range(14):
    t=len((reach[e]|{e})&term)
    C[e]=0 if not rows[e] or not t else 51 if e in reach[e] else t
    assert used[e]<=C[e],(rows,start,g,e,used[e],C[e])
   paths+=1
   if any(not (used[2*i]+used[2*i+1])for i in range(n)):continue
   allused+=1;assert all(rows[t]for t in term)
   q=[]
   for f in term:
    o=f^1
    q.append(2*min(C[f],C[o])+int(C[f]>C[o]))
    assert used[f]+used[o]<=q[-1]
   q.sort();v=0
   for k,b in enumerate(q,1):
    v+=b;assert l<=(v+1)*M[n-k]+v
 return paths,allused
paths=allused=0
for t,c,B in read('complement-rank3-bridgeless-n7.txt'):
 Renv=envelope(B)
 for trial in range(40):
  rows=[set()for i in range(14)]
  for b in B:
   for e in b:
    if random.randrange(5)==0:rows[e]={e^1};continue
    for i in range(n):
     if i==e//2:continue
     v=random.choice([None]+[p for p in b if p//2==i])
     if v is not None:rows[e].add(v)
  p,a=controls(rows,B,Renv,random.sample(range(128),4));paths+=p;allused+=a
print('PASS independent BFS paths',paths,'all-variable-use',allused)
