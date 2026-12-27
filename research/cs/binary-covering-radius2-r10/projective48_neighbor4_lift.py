from triangle_neighbors_bitparallel import *
from collections import Counter
import json,time
P=json.load(open('projective48-neighbor-points.json'))
def mul(a,b):
 s=0
 while b:
  if b&1:s^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return s
def scale(v,a):return sum(mul((v>>(2*i))&3,a)<<(2*i)for i in range(4))
stats=Counter();t=time.monotonic();unresolved=[];seen=set()
for line in open('projective48-neighbor4-marked-reps.txt'):
 root,*ids=map(int,line.split());S=[P[i]for i in ids];V={scale(x,a)for x in S for a in (1,2,3)}
 assert len(V)==48
 m=Counter(a^b for a,b in combinations(V,2));assert len(m)==255 and min(m.values())>=4
 for r in [P[root]]:
  Q=tuple(sorted([0,0]+[x^r for x in V]))
  if Q in seen:continue
  seen.add(Q);stats['marked']+=1
  B,ne,E,dat=prep_projected([q<<2 for q in Q],[0,1,2,3])
  if B is None:stats['xor contradiction']+=1;continue
  z=bitparallel(B,E)
  if z is None:stats['over22bits']+=1;unresolved.append(Q);continue
  alive,n=z;stats['firstbit assignments']+=n;stats['firstbit survivors']+=alive.bit_count()
  stats.update(check(B,E,dat,setbits(alive)))
print(stats,'seconds',time.monotonic()-t)
json.dump(unresolved,open('projective48-neighbor4-orbit-unresolved.json','w'))
