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
 owner=[-1]*len(fs);match=[-1]*len(src)
 def aug(i,seen):
  for j in edges[i]:
   if j in seen:continue
   seen.add(j)
   if owner[j]<0 or aug(owner[j],seen):
    owner[j]=i;match[i]=j;return True
  return False
 for i in sorted(range(len(src)),key=lambda i:len(edges[i])):aug(i,set())
 missing=[src[i]for i,j in enumerate(match)if j<0]
 for k in missing:classmiss[sum(x if x<=2 else x-5 for x in k)]+=1
 nz=collections.Counter(sum(x!=0 for x in d)for d in missing)
 import json
 revkeys={v:k for k,v in fs.items()}
 json.dump({'n':n,'unmatched':[[''.join(map(str,src[i])),[list(revkeys[j])for j in edges[i]]]for i,j in enumerate(match)if j<0]},open(f'dbchecksum-exceptions-{n}.json','w'))
 print(n,'total',len(src),'helpers',len(fs),'matched',len(src)-len(missing),'miss',len(missing),'zero',classz,'miss by sum',classmiss,'lifts',lcounts,'helper degree',collections.Counter(rev.values()),'nz miss',nz,'sec',round(time.monotonic()-st,2),flush=True)
for n in map(int,sys.argv[1:]):go(n)
