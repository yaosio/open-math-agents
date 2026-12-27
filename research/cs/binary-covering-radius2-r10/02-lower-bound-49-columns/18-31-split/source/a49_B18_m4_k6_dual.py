"""Classify projected B configurations k6 via dual parity check [10,6,3]."""
import itertools,collections,json
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{v^c for v in S}
   for d in set(range(16))-U:
    G.append(tuple((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)^(d if i&8 else 0)for i in range(16)))
P=set(itertools.combinations(range(1,16),5));R=[]
while P:
 a=min(P);orb={tuple(sorted(g[x]for x in a))for g in G};hit=P&orb;P-=hit
 H=sorted(set(range(1,16))-set(a))
 # kernel of 4x10 binary matrix; compute basis by greedy XOR span.
 basis=[];span={0}
 for x in range(1,1<<10):
  z=0
  for j,h in enumerate(H):
   if x>>j&1:z^=h
  if z==0 and x not in span:
   basis.append(x);span|={y^x for y in span}
 assert len(basis)==6
 cols=[sum(((x>>j)&1)<<i for i,x in enumerate(basis))for j in range(10)]
 assert all(sum((v&u).bit_count()%2 for v in cols)>=3 for u in range(1,64))
 R.append(cols)
 print('complement',a,'orbit',len(hit),'columns',cols,'weights',dict(collections.Counter(sum((v&u).bit_count()%2 for v in cols)for u in range(1,64))),flush=True)
json.dump(R,open('a49-B18-m4-k6-dual-orbits.json','w'));print('orbits',len(R))
