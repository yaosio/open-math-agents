"""Mean-balanced canonical phases on valid integer-lifted difference
necklaces. For centered sum +4, choose a 2 entry whose lift -3
starts an actual ternary representative; then use checksum zero."""
exec(open('db_checksum_marker.py').read().split('def go(')[0])
def lifts(k):
 c=tuple(x if x<=2 else x-5 for x in k)
 if sum(c)==-1:return [c]
 assert sum(c)==4
 D=[]
 for i,x in enumerate(c):
  if x!=2:continue
  d=c[i:]+c[:i]
  w=[0]
  for a in d[1:]:w.append(w[-1]-a)
  if max(w)-min(w)<=2:D.append((-3,)+d[1:])
 assert D
 return D
def liftphase(d):
 n=len(d);s=sum(i*x for i,x in enumerate(d))%n
 r=(-s)%n
 e=d[r:]+d[:r]
 assert sum(i*x for i,x in enumerate(e))%n==0
 return tuple(x%5 for x in e)
def go(n):
 st=time.monotonic();src=sorted({key(w)for w in itertools.product(range(3),repeat=n)})
 fs={};edges=[];rev=collections.Counter();lcounts=collections.Counter();classmiss=collections.Counter();classz=collections.Counter()
 for k in src:
  ds=lifts(k);lcounts[len(ds)]+=1
  opts=[]
  for d in {liftphase(d)for d in ds}:
   for z in range(1,5):
    e=canon(((d[0]-z)%5,(d[1]+z)%5)+d[2:])
    if free(e):
     if e not in fs:fs[e]=len(fs)
     opts.append(fs[e])
  edges.append(tuple(set(opts)))
  for i in edges[-1]:rev[i]+=1
  if not opts:classz[sum(x if x<=2 else x-5 for x in k)]+=1

 # Union source vertices sharing helpers. Components with distinct
 # helper sets are independent matching problems.
 P=list(range(len(src)))
 def root(x):
  while P[x]!=x:P[x]=P[P[x]];x=P[x]
  return x
 owner={}
 for i,E in enumerate(edges):
  for j in E:
   if j in owner:P[root(i)]=root(owner[j])
   else:owner[j]=i
 components=collections.defaultdict(list)
 for i in range(len(src)):components[root(i)].append(i)
 sizes=collections.Counter((len(v),len({e for i in v for e in edges[i]}))for v in components.values())
 maxdeg=max(map(len,components.values()))
 records=[];deficient=[];colliding=0;dense=0
 for v in components.values():
  h={e for i in v for e in edges[i]}
  if len(v)>1:
   colliding+=len(v)
   if len(h)<len(v):deficient.append(v)
   if any(sum(x!=0 for x in src[i])>7 for i in v):dense+=1
   records.append({'src':[''.join(map(str,src[i]))for i in v],'helpers':len(h),'edges':[list(edges[i])for i in v]})
 print(n,'components',len(components),'max source size',maxdeg,'hist',sizes,'colliding sources',colliding,'dense components',dense,'obvious deficient components',len(deficient),'sec',round(time.monotonic()-st,2),flush=True)
 import json
 json.dump(records,open(f'dbchecksum-components-{n}.json','w'))

for n in map(int,sys.argv[1:]):go(n)
