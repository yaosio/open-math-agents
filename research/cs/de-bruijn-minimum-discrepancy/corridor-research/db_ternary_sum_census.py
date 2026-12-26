import itertools,sys,collections
def key(w):
 p=[(w[-1]-w[0]-1)%5]+[(a-b)%5 for a,b in zip(w,w[1:])]
 return min(tuple(p[i:]+p[:i])for i in range(len(w)))
for n in map(int,sys.argv[1:]):
 masks={};rich={}
 for w in itertools.product(range(3),repeat=n):
  k=key(w);bit=1<<(sum(w)%5);masks[k]=masks.get(k,0)|bit
  if min(w.count(a) for a in range(3))>=4:rich[k]=rich.get(k,0)|bit
 print(n,len(masks),collections.Counter(v.bit_count()for v in masks.values()),'sums',[sum(bool(v&1<<i)for v in masks.values())for i in range(5)],'rich',len(rich),collections.Counter(v.bit_count()for v in rich.values()),flush=True)
