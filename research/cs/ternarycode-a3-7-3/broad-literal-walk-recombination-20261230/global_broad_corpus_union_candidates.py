"""Generate overlapping multi-parent candidate pools from the broader
valid99 corpus, distinct from prior anchor0 library. Registered literal
canonical sets (no guessed relative isometry). Every pool checked only
for constructive target; cap/negative not global nonexistence."""
import struct,sys,random,itertools as I,json
from pathlib import Path
import numpy as np
f=open(sys.argv[1],'rb');n,d,b,e,m=struct.unpack('<IIIqI',f.read(24));f.read(m*12);A=np.frombuffer(f.read(),dtype='<u2').reshape(n,99)
B=[sum(1<<int(v) for v in a) for a in A];rng=random.Random(294)
# 12 diverse reference classes spread across newly discovered corpus.
seeds=[rng.randrange(3735,n)]
sample=rng.sample(range(3735,n),6000)
while len(seeds)<12:
 p=min(sample,key=lambda i:max((B[i]&B[j]).bit_count() for j in seeds));seeds.append(p);sample.remove(p)
pools={};stats=[]
for i in seeds:
 S=B[i];nei=[(int((S&q).bit_count()),j) for j,q in enumerate(B) if j!=i and 50<=(S&q).bit_count()<=91]
 bins={}
 for z,j in nei:bins.setdefault(z//5,[]).append(j)
 J=[]
 for k,js in sorted(bins.items(),reverse=True):rng.shuffle(js);J.extend(js[:8])
 J=J[:50]
 stats.append(dict(seed=i,neighbors=len(nei),chosen=len(J)))
 for k in (2,3):
  for L in I.combinations(J,k):
   z=S
   for j in L:z|=B[j]
   count=z.bit_count()
   if 107<=count<=175:pools.setdefault(z,[i,*L])
print('generated',len(pools),'reference stats',stats,flush=True)
by={}
for z,L in pools.items():by.setdefault((z.bit_count()//5,len(L)),[]).append((z,L))
for q in by.values():rng.shuffle(q)
out=[]
while len(out)<6000 and any(by.values()):
 for k in sorted(by):
  if by[k]:out.append(by[k].pop())
  if len(out)>=6000:break
with open(sys.argv[2],'w') as f:
 print(len(out),file=f)
 for z,L in out:
  q=[]
  while z:y=z&-z;z-=y;q.append(y.bit_length()-1)
  print(len(q),*q,file=f)
Path(sys.argv[3]).write_text(json.dumps(dict(stats=stats,eligible=len(pools),parent_ids=[L for z,L in out],sizes=[z.bit_count() for z,L in out])))
