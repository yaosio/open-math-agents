import triangle_quotient_lift as M
from triangle_neighbors_bitparallel import *
import time
t=time.time();seen=set()
for p in sorted(Path('triangle-seeds').glob('*.txt')):
 A0=list(map(int,p.read_text().split()))
 if len(A0)!=50:print('bad',p);continue
 m=[0]*1024
 for x,y in combinations(A0,2):m[x^y]+=1
 holes=[i for i in range(1,1024) if not m[i]]
 # preserve best and structurally different near seeds; skip obviously poor >14 hole seeds
 if len(holes)>14:continue
 M.A=A0;M.r=m;M.holes=holes
 SP=M.spans();eligible=[(H,tr) for H,tr in SP.items() if all(sum(m[h^z] for z in H)>=4 for h in holes)]
 stats=Counter();n=0
 for H,tr in eligible:
  B,ne,E,dat=M.prepare(H,tr)
  if B is None:stats['xor contradiction']+=1;continue
  r=bitparallel(B,E)
  if r is None:stats['unresolved']+=1;continue
  alive,nn=r;stats['bit0 capacity fail']+=nn-alive.bit_count()
  stats.update(check(B,E,dat,setbits(alive)))
 print(p.name,'holes',len(holes),'triangle spans',len(SP),'eligible',len(eligible),stats,'sec',time.time()-t,flush=True)
