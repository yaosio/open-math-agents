import json,gzip,collections,time,ctypes,random
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
f=ctypes.CDLL('./key_waste.so').key_waste
f.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_uint,ctypes.c_uint,ctypes.c_uint]
f.restype=ctypes.c_uint
rng=random.Random(1);samples=collections.defaultdict(list);counts=collections.Counter()
for mode,obj in stream_items('root-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj
 if r['rule'][0]!='grouped':continue
 P=r['P'];k=r['k'];b=r['b'];key=(len(P),k,b)
 counts[key]+=1
 if len(samples[key])<200:samples[key].append(P)
 else:
  ix=rng.randrange(counts[key])
  if ix<200:samples[key][ix]=P
t=time.monotonic();results={}
for (n,k,b) in sorted(samples,key=lambda key:-counts[key]):
 c=collections.Counter();fraction=0
 for P in samples[n,k,b]:
  z=f((ctypes.c_uint16*n)(*P),n,k,b)
  tot=z>>16;cov=z&65535
  c['samples']+=1;c['all']+=int(cov==tot);c['any']+=int(cov>0);fraction+=cov/max(1,tot)
 print((n,k,b),counts[n,k,b],dict(c),round(fraction/c['samples'],4),flush=True)
 results[str((n,k,b))]=dict(c,count=counts[n,k,b],fraction=fraction/c['samples'])
print('seconds',time.monotonic()-t,flush=True)
json.dump(results,open('key-waste-profile.json','w'))
