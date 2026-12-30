from math import comb
from pathlib import Path
import json
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
E=list(range(3,8));R=[([2*K(k,i) for i in E],-99*K(k,0)) for k in range(1,8)]
R.append(([2*(K(2,i)+K(3,i)) for i in E],180-99*(K(2,0)+K(3,0))))
for q in json.loads(Path('../scratch-cache/hole-radial-joint-all-selected.json').read_text()):R.append((q['direction'],q['bound']))
M=R+[([2*(7-i) for i in E],7*(3334-100)),([-2*(7-i) for i in E],-7*(3416-100))]
for name,limits,rows in [('all-before',[(775,1238),(1256,1759),(472,1416),(949,1776),(17,350)],R),('all-marginal',[(775,1147),(1260,1752),(481,1411),(959,1770),(46,347)],M)]:
 with open(f'../scratch-cache/histogram-count-{name}.in','w') as f:
  print(*[v for q in limits for v in q],file=f);print(len(rows),file=f)
  for a,b in rows:print(*a,b,file=f)
  print(*[2*K(6,i) for i in E],99*K(6,0),file=f)
