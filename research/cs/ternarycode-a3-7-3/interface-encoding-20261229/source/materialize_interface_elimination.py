"""Eliminate existential pair signature exactly; equivalent master on occupancy vars."""
import json,itertools,collections,time
from math import prod
data=json.load(open('/tmp/a373-interface-master-rules.json'));G=collections.defaultdict(lambda:collections.defaultdict(list))
for a,b,q,m in data:G[a,b][m].append(tuple(q))
@__import__('functools').lru_cache(None)
def minsets(M):
 out=[]
 for k in range(2,len(M)+1):
  for s in itertools.combinations(M,k):
   v=65535
   for m in s:v&=m
   if v:continue
   if not any(set(t)<=set(s) for t in out):out.append(s)
 return out
nums=collections.Counter();combos=0;start=time.monotonic()
for gg in G.values():
 for ms in minsets(tuple(sorted(gg))):
  n=prod(len(gg[m]) for m in ms);nums[len(ms)]+=n;combos+=n
print('minimal incompatible mask family raw combinations',nums,'total',combos,flush=True)
if combos>3500000:raise SystemExit('cap before materializing')
Q=set()
for gg in G.values():
 for ms in minsets(tuple(sorted(gg))):
  for qq in itertools.product(*(gg[m] for m in ms)):
   Q.add(tuple(sorted(set().union(*qq))))
print('unique clauses',len(Q),'seconds',time.monotonic()-start,flush=True)
json.dump(sorted(Q),open('/tmp/a373-interface-materialized-cuts.json','w'))
