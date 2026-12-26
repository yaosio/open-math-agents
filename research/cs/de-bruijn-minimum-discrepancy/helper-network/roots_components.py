from roots_global import *
from sort_global import normalize,path
from random import Random
from collections import deque
def graph(N,pa,pb,tries=100):
 bad,rootK,exc,R=go(N,pa,pb);st=time.monotonic()
 # Independent checks of paths stopping before inconsistent colors.
 done=Counter();steps=0;r=Random(991+N)
 for _ in range(tries):
  V=normalize(tuple(r.randrange(3)for _ in range(N)));v=tuple(x%5 for x in V)
  if key(v)in exc:done['exception']+=1;continue
  B=[b for b in set(range(5))-set(v[1:])if free((b,)+v[1:])]
  assert len(B)==1
  b=B[0];pr=None;n=0
  for W in path(V,b,threshold=None):
   h=(b,)+tuple(a%5 for a in W[1:]);n+=1
   if key(h)in bad:
    assert pr is not None and key(pr)in rootK,('missing preambiguity root',V,pr,h)
    done['preinconsistent']+=1;break
   pr=h
  else:
   assert key(pr)in rootK,('missing sorted root',V,pr)
   done['sorted']+=1
  steps+=n-1
 print('path validation',N,done,'steps',steps,'sec',round(time.monotonic()-st,3),flush=True)
 P=[5**i for i in range(N)]
 def code(h):return sum(a*p for a,p in zip(h,P))
 # Union at orbit keys first, then oriented local edges.
 data={code(h):h for h in R};keys={u:key(h)for u,h in data.items()};idx={k:i for i,k in enumerate(rootK)}
 parent=list(range(len(idx)));size=[1]*len(idx)
 def root(i):
  while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
  return i
 def union(a,b):
  a,b=root(a),root(b)
  if a==b:return
  if size[a]<size[b]:a,b=b,a
  parent[b]=a;size[a]+=size[b]
 ix={u:idx[k]for u,k in keys.items()}
 edges=0
 for u,h in data.items():
  a=ix[u]
  for x,p in zip(h,P):
   for y in range(x+1,5):
    v=u+(y-x)*p
    if v in data:union(a,ix[v]);edges+=1
 counts=Counter(root(i)for i in range(len(idx)))
 print('root graph',N,'oriented',len(data),'orbits',len(idx),'edges',edges,'components',len(counts),'largest',max(counts.values()),'sizes common',Counter(counts.values()).most_common(12),'sec',round(time.monotonic()-st,3),flush=True)
 # Select representative with smallest difference support, then key.
 reps={}
 for h,i in ix.items():
  k=keys[h];rk=root(i);z=(sum(x!=0 for x in k),k,data[h])
  if rk not in reps or z<reps[rk]:reps[rk]=z
 print('representative supports',Counter(z[0]for z in reps.values()),flush=True)
 json.dump([{'helper':list(z[2]),'key':list(z[1]),'support':z[0]}for z in sorted(reps.values())],open(f'root-component-reps-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for N in map(int,sys.argv[1:]):graph(N,pa,pb)
