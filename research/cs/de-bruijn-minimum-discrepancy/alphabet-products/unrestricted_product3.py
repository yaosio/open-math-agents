"""All 2×3 CRT products at order 3, using necessary local discrepancy pruning.
We needn't suppose optimal ternary factors. For each of the eight binary
phase offsets, its product with the first t ternary symbols occurs as an
actual contiguous block of the full CRT product (since gcd(8,27)=1).
Thus any pairwise prefix range >3 in any alignment rules out the whole
partial ternary word, without enumerating remaining letters."""
from collections import Counter
from itertools import product
from test_product import db,disc
U=[[0,0,0,1,0,1,1,1],[0,0,0,1,1,1,0,1]]
assert {tuple(u) for u in U}=={(0,0,0)+t for t in product(range(2),repeat=5) if db((0,0,0)+t,2,3)}
pairs=[(i,j) for i in range(6) for j in range(i)];pids=[[(z,i,j) for z,(i,j) in enumerate(pairs) if x in (i,j)] for x in range(6)]
for u in U:
 C=[[0]*6 for _ in range(8)]
 lo=[[0]*15 for _ in range(8)];hi=[[0]*15 for _ in range(8)]
 w=[];seen=set();stats=Counter()
 def go():
    stats['nodes']+=1
    if len(w)==27:
      if db(w,3,3):
       stats['all_local_pass']+=1
       p=[3*u[t%8]+w[t%27] for t in range(216)]
       assert db(p,6,3)
       stats['full_pass']+=disc(p,6)<=3
      return
    t=len(w)
    for a in ([0] if t<3 else range(3)):
      win=tuple(w[-2:]+[a])
      if t>=2 and win in seen:continue
      moves=[];safe=True
      for phase in range(8):
        x=3*u[(t+phase)%8]+a; C[phase][x]+=1;changes=[]
        for z,i,j in pids[x]:
          v=C[phase][i]-C[phase][j];l,h=lo[phase][z],hi[phase][z]
          changes.append((z,l,h));lo[phase][z]=min(l,v);hi[phase][z]=max(h,v)
          if hi[phase][z]-lo[phase][z]>3:safe=False
        moves.append((phase,x,changes))
        if not safe:break
      if safe:
        if t>=2:seen.add(win)
        w.append(a);go();w.pop()
        if t>=2:seen.remove(win)
      else:stats['pruned']+=1
      for phase,x,changes in moves:
        C[phase][x]-=1
        for z,l,h in changes:lo[phase][z],hi[phase][z]=l,h
 go()
 print(u,stats)
