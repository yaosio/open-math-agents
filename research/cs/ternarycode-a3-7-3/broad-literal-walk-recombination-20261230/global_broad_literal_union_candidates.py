"""Recombine several deliberately aligned walk descendants from each
broad parent. Choose diverse deletion/addition patterns, not arbitrary
orientation mismatches. Every candidate pool is explicitly stored with
literal provenance and can be regenerated deterministically."""
import sys,random,collections,json
from pathlib import Path
f=open(sys.argv[1]);n=int(next(f));G=collections.defaultdict(list)
for j,line in enumerate(f):
 a,*S=map(int,line.split());assert len(set(S))==99;G[a].append((sum(1<<w for w in S),j))
assert sum(map(len,G.values()))==n
r=random.Random(29401);D={};stats=[]
for i,Q in G.items():
 S=Q[0][0];seen=set()
 B=Q[1:];r.shuffle(B)
 # Pick far/diverse descendants across the local walk cloud.
 L=[Q[0]];B=B[:300]
 while len(L)<min(60,len(Q)) and B:
  x=max(B,key=lambda x:min((x[0]^y[0]).bit_count() for y in L));L.append(x);B.remove(x)
 for k in (3,4,5):
  for _ in range(1200):
   V=r.sample(L,k);z=0
   for v,j in V:z|=v
   count=z.bit_count()
   if 107<=count<=175:D.setdefault(z,[j for v,j in V])
 stats.append([i,len(Q),len(L),len(D)])
bins={}
for z,J in D.items():bins.setdefault((z.bit_count()//5,len(J)),[]).append((z,J))
for q in bins.values():r.shuffle(q)
limit=int(sys.argv[4]) if len(sys.argv)>4 else 6000
out=[]
while len(out)<limit and any(bins.values()):
 for k in sorted(bins):
  if bins[k]:out.append(bins[k].pop())
  if len(out)>=limit:break
from contextlib import nullcontext
with (nullcontext(sys.stdout) if sys.argv[2]=='-' else open(sys.argv[2],'w')) as f:
 print(len(out),file=f)
 for z,J in out:
  q=[]
  while z:y=z&-z;z-=y;q.append(y.bit_length()-1)
  print(len(q),*q,file=f)
if sys.argv[3]!='-':Path(sys.argv[3]).write_text(json.dumps(dict(stats=stats,eligible=len(D),parent_ids=[J for z,J in out],sizes=[z.bit_count() for z,J in out])))
print('eligible',len(D),'selected',len(out),'stats',stats,file=sys.stderr)
