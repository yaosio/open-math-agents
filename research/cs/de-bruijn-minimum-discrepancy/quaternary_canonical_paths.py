"""Study shortest valid colored orbit routes from forced binary classes to core."""
import sys,itertools,collections
from quaternary_seven_core import seven_core as calc
for n in map(int,sys.argv[1:] or ['5','6','7','8']):
 m=4**(n-1);L=4*m;F=lambda s:s%m*4+(s//m+1)%4
 oid=[-1]*L;O=[];forced=[];d=[];D=[]
 for s in range(L):
  if oid[s]>=0:continue
  q=[];v=s;A=set(range(4))
  while oid[v]<0:
   oid[v]=len(O);q.append(v)
   z=v;ss=set()
   for i in range(n):ss.add(z%4);z//=4
   if len(ss)==1:A-=ss
   if ss<={0,1}:A-={0,1}
   if ss<={1,2}:A-={1,2}
   v=F(v)
  O.append(q);f=len(A)==1;forced.append(f)
  z=s;a=[0]*n
  for i in range(n-1,-1,-1):a[i]=z%4;z//=4
  dd=[(a[-1]-a[0]-1)%4]+[(a[i-1]-a[i])%4 for i in range(1,n)];D.append(dd)
  d.append(3 if f else (2*dd.count(3)-sum(x==y==3for x,y in zip(dd,dd[1:]+dd[:1])))%4)
 d0,p0,_=calc(n);core={oid[s]for s in d0};adj=[[]for _ in O]
 for i,q in enumerate(O):
  if i in core:continue
  for r,u in enumerate(q[:n]):
   a=u//m
   for e in (1,2,3):
    v=(a+e)%4*m+u%m;j=oid[v]
    if j==i or j in core:continue
    if (d[i]-d[j])%4==e:adj[i].append((j,r,e))
 dist={};par={};queue=[]
 for u,du in d0.items():
  if p0.get(u,F(u))!=F(u):continue
  v=(du-1)%4*m+u%m;j=oid[v]
  if j not in core and d[j]==(u//m+1)%4 and j not in dist:
   dist[j]=1;par[j]=(-1,0,0);queue.append(j)
 for i in queue:
  for j,r,e in adj[i]:
   if j not in dist:dist[j]=dist[i]+1;par[j]=(i,r,e);queue.append(j)
 f=[i for i in range(len(O))if forced[i]and i not in core]
 print(n,'forced distance',collections.Counter(dist.get(i,-1)for i in f),flush=True)
 for w in range(1,n):
  u=sum(4**(n-1-j) for j in range(w))
  i=oid[u]
  if i in core:continue
  path=[];j=i
  while j in par and j>=0:
   path.append(''.join(map(str,D[j]))+':'+str(d[j]));j=par[j][0]
  print('w',w,'|',' -> '.join(path),flush=True)
