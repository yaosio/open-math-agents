import random,itertools,subprocess,re
from collections import Counter,deque
from pathlib import Path
r=random.Random(718)
def labels(groups,counts):
 opts=[]
 for i,G in enumerate(groups):opts.append([sum(1<<x for x in P)for P in itertools.combinations(G,counts[i])])
 return [sum(x)for x in itertools.product(*opts)]
def distance(n,A,start):
 d={start:0};q=deque([start])
 while q:
  u=q.popleft()
  for p,e in A:
   if u>>(p//2)&1!=p%2:continue
   v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
   if v not in d:d[v]=d[u]+1;q.append(v)
 return max(d.values())
cases=0
for n in (3,4):
 for _ in range(25):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p//2!=e//2]
  A=r.sample(U,r.randrange(3,7));pc=Counter(p//2 for p,e in A if p%2);ec=Counter(e//2 for p,e in A if e%2)
  topo=sorted((p//2,e//2)for p,e in A);out=[[j for j,(a,b)in enumerate(topo)if a==i]for i in range(n)];inc=[[j for j,(a,b)in enumerate(topo)if b==i]for i in range(n)]
  OO=labels(out,pc);II=labels(inc,ec);good0=goodAny=0
  for p,e in itertools.product(OO,II):
   B=[(2*a+(p>>j&1),2*b+(e>>j&1))for j,(a,b)in enumerate(topo)]
   good0=max(good0,distance(n,B,0));goodAny=max(goodAny,*(distance(n,B,x)for x in range(1<<n)))
  Path('sign-topology-control.rules').write_text(''.join(f'{p} {e}\n'for p,e in A))
  for mode,good in ((0,good0),(1,goodAny)):
   s=subprocess.check_output(['./sign_profile_topology_any','sign-topology-control.rules','0','1','999',str(mode)],text=True)
   m=re.search(r'DONE topologies 0 1 tested \d+ best (\d+)',s);assert m and int(m[1])==good,(n,A,mode,good,s)
  cases+=1
print('Independent exhaustive sign-profile controls',cases,'both start0 and arbitrary-start margin normalization match')
