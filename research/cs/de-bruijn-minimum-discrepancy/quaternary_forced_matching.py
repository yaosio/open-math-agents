"""Measure structural Hall candidates: forced binary orbit -> free neighbor
capable of attaching it at an allowed constant depth."""
import itertools,sys,time
from collections import defaultdict,Counter
for n in map(int,sys.argv[1:] or ['4','5','6','7','8','9']):
 m=4**(n-1);L=4*m;F=lambda s:(s%m)*4+(s//m+1)%4
 oid=[-1]*L;O=[];A=[]
 for s in range(L):
  if oid[s]>=0:continue
  q=[];t=s;d={0,1,2,3}
  while oid[t]<0:
   oid[t]=len(O);q.append(t)
   z=t;v=set()
   for _ in range(n):v.add(z%4);z//=4
   if len(v)==1:d-=v
   if v<={0,1}:d-={0,1}
   if v<={1,2}:d-={1,2}
   t=F(t)
  O.append(q);A.append(d)
 root={oid[s]for s in (0,4,8,12)}
 forced={j for j,V in enumerate(A)if V=={3}and j not in root}
 free={j for j,V in enumerate(A)if len(V)==4 and j not in root}
 adj=defaultdict(set);rev=defaultdict(set);req=defaultdict(set)
 for o in forced:
  for v in O[o]:
   u=2*m+v%m;p=oid[u];d=v//m+1
   if p in free and d%4 in A[p]:
    adj[o].add(p);rev[p].add(o);req[o,p].add(d%4)
 print(n,'forced',len(forced),'free',len(free),'child degree min/max',min(map(len,adj.values()),default=0),max(map(len,adj.values()),default=0),'missing',len(forced-set(adj)),'parent degree max',max(map(len,rev.values()),default=0),'counts',Counter(map(len,rev.values())),flush=True)
