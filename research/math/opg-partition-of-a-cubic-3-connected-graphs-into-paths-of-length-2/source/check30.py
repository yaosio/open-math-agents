"""Explicit certificates for all nine published order-30 nontraceable graphs."""
import itertools,functools,json,time,pathlib
from signatures import decode,is3conn
def factor(adj):
 n=len(adj);choices=[set() for _ in adj]
 triples={}
 for b in range(n):
  for a,c in itertools.combinations([j for j in range(n) if adj[b]>>j&1],2):
   t=(1<<a)|(1<<b)|(1<<c)
   triples[t]=(a,b,c)
   for v in (a,b,c):choices[v].add(t)
 calls=0
 @functools.lru_cache(None)
 def rec(rem):
  nonlocal calls;calls+=1
  if not rem:return ()
  opts=None;rr=rem
  while rr:
   b=rr&-rr;rr^=b
   ts=[p for p in choices[b.bit_length()-1] if p&rem==p]
   if not ts:return None
   if opts is None or len(ts)<len(opts):opts=ts
   if len(opts)==1:break
  for t in opts:
   z=rec(rem^t)
   if z is not None:return (triples[t],)+z
  return None
 return rec((1<<n)-1),calls
def verify(a,p):
 assert sorted(itertools.chain.from_iterable(p))==list(range(len(a)))
 assert all(a[x]>>y&1 and a[y]>>z&1 for x,y,z in p)
out=[]
for i,d in enumerate(json.load(open('p3/results/nontraceable30.json'))):
 a=decode(d['g6'].encode())
 assert len(a)==30 and all(x.bit_count()==3 for x in a) and is3conn(a)
 assert sorted(d['edges'])==[[x,y] for x in range(30) for y in range(x+1,30) if a[x]>>y&1]
 p,calls=factor(a);assert p is not None;verify(a,p)
 print(i+1,'30 vertices, 3-connected, factor',p,'search nodes',calls)
 out.append(dict(d,factor=p,nodes=calls))
pathlib.Path('p3/results/nontraceable30-certificates.json').write_text(json.dumps(out,indent=2))
