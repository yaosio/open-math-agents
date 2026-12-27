"""Verify the full 105-orbit catalogue without using a published classification."""
import itertools,json,collections
R=json.load(open('a49-B18-root8-k4-full-orbits.json'))
G=[]
for a in range(1,16):
 for b in range(1,16):
  if b==a:continue
  s={0,a,b,a^b}
  for c in range(1,16):
   if c in s:continue
   t=s|{x^c for x in s}
   for d in range(1,16):
    if d in t:continue
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
assert len(G)==20160
P=set()
for a in itertools.combinations_with_replacement(range(16),6):
 b=tuple(sorted((1,2,4,8)+a))
 if all(sum((u&v).bit_count()%2 for v in b)>=3 for u in range(1,16)):P.add(b)
assert len(P)==23767
for i,a in enumerate(R):
 orbit={tuple(sorted(g[x]for x in a))for g in G}
 hit=orbit&P
 assert hit,(i,a)
 P-=hit
assert not P
print('PASS 105 distinct orbits cover all 23,767 normalized [10,4,3] candidates')
