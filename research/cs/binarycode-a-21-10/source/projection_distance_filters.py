# Exact odd-cardinality Krawtchouk filters on 20-pair/3-single projection profiles.
from pathlib import Path
from math import comb
C=lambda a,b:comb(a,b) if 0<=b<=a else 0
K=lambda k,d:sum((-1)**i*C(d,i)*C(21-d,k-i) for i in range(k+1))
for p in sorted(Path('a21-binary-code/experiments').glob('projection-survivors-*.txt')):
 a,b,c=map(int,p.stem.split('-')[-3:]);rows=[tuple(map(int,l.split())) for l in p.read_text().splitlines()];good=[];oddKpass=0;parityCuts=0
 for r in rows:
  cnt={d:0 for d in (10,12,14,16,18,20)};cnt[20]=20;cnt[12]=190+sum(r[:3]);
  for d in [a,b,c]:cnt[d]+=1
  cnt[10]=903-sum(cnt.values());assert min(cnt.values())>=0
  if any(42*C(21,k)+2*sum(v*K(k,d) for d,v in cnt.items())<0 for k in range(22)):continue
  oddKpass+=1
  S=sum((d-10)//2*v for d,v in cnt.items());Q=sum(((d-10)//2)**2*v for d,v in cnt.items())
  if S%2 and S>315 and 2*(2*Q-S-1155)<S-315:parityCuts+=1;continue
  good.append(r)
 print((a,b,c),'before',len(rows),'oddKpass',oddKpass,'newParityCuts',parityCuts,'survivors',len(good))
 p.with_name(p.name.replace('projection-survivors','projection-krawtchouk-survivors')).write_text(''.join(' '.join(map(str,r))+'\n' for r in good))
