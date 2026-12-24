import collections,time,json,gzip
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
shapes=collections.Counter();by_n=collections.Counter();parentPure=collections.Counter()
for mode,obj in stream_items('root-topological-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj
 if r['rule'][0]!='grouped':continue
 n=len(r['P']);g=r['rule'][1];modes=set()
 for D,U,c,rev,f,rr,ps in g:
  a=(D.bit_count(),U.bit_count(),bool(c),bool(rev))
  shapes[a]+=1;by_n[n,a[:2]]+=1
  modes.add(a[:2])
 if len(modes)==1:parentPure[next(iter(modes))]+=len(g)
print('shapes',shapes.most_common(30))
print('groups no cuts',sum(v for k,v in shapes.items() if k[:2]==(0,0)))
print('pure parents group counts',parentPure)
print('by n no cuts',[(n,by_n[n,(0,0)])for n in range(16,0,-1)])
