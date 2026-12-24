"""Derive upper bounds for more-informed states from verified upper
contracts. Adding a comparison as GIVEN knowledge cannot increase
the optimal remaining budget. Exact reduction/duality preserve value.
The provenance stores the parent row and orientation for every result.
"""
import argparse,json,struct,collections,time
from projection_bound import below,add
from disk_oracle import normalize
from forward_lower import same
from itertools import combinations
p=argparse.ArgumentParser();p.add_argument('--extra');p.add_argument('--min-size',type=int,default=15);p.add_argument('--output',default='upper-strengthened');a=p.parse_args()
base=json.load(open('combined-upper.json'))
if a.extra:base+=json.load(open(a.extra))
D={(tuple(P),k):v for P,k,v,_ in base};out={};t=time.time()
for i,(P,k,v,src) in enumerate(base):
 P=tuple(P);n=len(P)
 if n<a.min_size:continue
 B=below(P)
 for x,y in combinations(range(n),2):
  if ((P[x]|B[x])>>y)&1:continue
  for q,r in [(x,y),(y,x)]:
   Q,j=normalize(add(P,q,r),k)
   if len(Q)<13:continue
   if v>=D.get((Q,j),999) or v>=out.get((Q,j),(999,))[0]:continue
   out[Q,j]=v,i,q,r
print('new raw upper facts',len(out),'size distribution',dict(collections.Counter(len(P) for P,k in out)),'seconds',time.time()-t,flush=True)
# Independently check every recorded transition using its asserted
# original parent, rather than trusting generator hash equivalence.
for (Q,j),(v,i,x,y) in out.items():
 P,k,u,src=base[i];P=tuple(P)
 assert v==u and x!=y and not((P[x]|below(P)[x])>>y&1)
 R,r=normalize(add(P,x,y),k)
 assert r==j and same(R,r,Q,j)
rows=[[P,k,v,['strengthen',i,x,y]] for (P,k),(v,i,x,y) in out.items()]
json.dump(rows,open(a.output+'.json','w'),separators=(',',':'))
with open(a.output+'.bin','wb') as f:
 data=open('combined-upper.bin','rb').read();f.write(data)
 if a.extra:
  for P,k,v,_ in json.load(open(a.extra)):f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
 for P,k,v,src in rows:f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
print('VERIFIED strengthening transitions',len(rows),flush=True)
