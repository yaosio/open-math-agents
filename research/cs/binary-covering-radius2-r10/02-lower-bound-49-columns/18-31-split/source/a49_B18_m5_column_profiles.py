"""All projected B configurations for m_B(g)=5, singleton length8 eval min3."""
import itertools,collections,json,time
B=[1,2,4,8];P=set()
for c in itertools.combinations_with_replacement(range(16),4):
 a=tuple(sorted(B+list(c)))
 if all(sum((x&u).bit_count()%2 for x in a)>=3 for u in range(1,16)):P.add(a)
print('normalized',len(P),'patterns')
# classify GL4 orbits by direct action, 20160 transformations
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{v^c for v in S}
   for d in set(range(16))-U:
    G.append(tuple((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)^(d if i&8 else 0)for i in range(16)))
R=[]
while P:
 a=min(P);orb={tuple(sorted(g[x]for x in a))for g in G};hit=P&orb;P-=hit;R.append(a)
 print('rep',a,'normalized orbit members',len(hit),'weights',dict(collections.Counter(sum((x&u).bit_count()%2 for x in a)for u in range(1,16))),flush=True)
print('orbits',len(R));json.dump(R,open('a49-B18-m5-column-orbits.json','w'))
