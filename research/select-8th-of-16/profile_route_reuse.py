"""Measure how many group relation transports can genuinely share one
verified route when twins in target posets are renamed canonically."""
import gzip,json,collections,time,hashlib
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
prev={};targetIDs={};views=set();rawviews=set();byN=collections.Counter();byFreq=collections.Counter();t=time.monotonic();ng=0
for mode,obj in stream_items('root-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj;P=tuple(r['P']);n=len(P);k=r['k'];b=r['b']
 if r['rule'][0]=='grouped':
  for D,U,c,rev,f,ref,ps in r['rule'][1]:
   if ref[0]=='node':T=prev[tuple(ref[1:])]
   else:_,tag,T,_,__=ref;T=tuple(T)
   if rev:T=below(T)
   m=len(T);S=((1<<n)-1)^(D|U)
   perm=[None]*16
   for x,y in zip(bits(S),f):perm[x]=y
   unused=iter([x for x in range(16)if x not in f])
   perm=[next(unused) if x is None else x for x in perm]
   # Target word and size identify a transport irrespective of lower-bound rank/budget.
   key=(T,m)
   if key not in targetIDs:targetIDs[key]=len(targetIDs)
   tid=targetIDs[key]
   p=sum(x<<(4*j) for j,x in enumerate(perm))
   rawviews.add((tid,p))
   B=below(T);cls=[(T[j],B[j])for j in range(m)]+[(-1,-1)]*(16-m)
   # Equivalent permutations: rename target twins, including all out-of-range keys.
   buckets={}
   for x,y in enumerate(perm):buckets.setdefault(cls[y],[]).append(x)
   norm=perm[:]
   for X in buckets.values():
    for x,y in zip(sorted(X),sorted(perm[x]for x in X)):norm[x]=y
   pn=sum(y<<(4*j)for j,y in enumerate(norm))
   v=(tid,pn);views.add(v);byN[n]+=1;ng+=1
 if len(prev)%10000==0:print('nodes',len(prev),'groups',ng,'raw distinct',len(rawviews),'twin distinct',len(views),'sec',round(time.monotonic()-t,1),flush=True)
 prev[sid,i]=P
print('FINAL groups',ng,'raw',len(rawviews),'twins',len(views),'target matrices',len(targetIDs),'ratio',len(views)/ng,'seconds',time.monotonic()-t,flush=True)
