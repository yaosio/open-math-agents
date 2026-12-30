"""Generate exact integer inequality descriptions for histogram-only benchmark."""
import json
from pathlib import Path
from math import comb
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
def rows(cuts=False):
 R=[([2*K(k,i) for i in range(3,8)],-100*K(k,0)) for k in range(1,8)]
 R.append(([2*(K(2,i)+K(3,i)) for i in range(3,8)],180-100*(K(2,0)+K(3,0))))
 if cuts:
  for kind in ('all','low'):
   for q in json.loads(Path(f'../scratch-cache/hole-radial-joint-{kind}-selected.json').read_text()):R.append((q['direction'],q['bound']))
 return R
for name,limits,cuts in [('before',[(775,800),(1533,1762),(793,1219),(1080,1479),(185,318)],False),('axis',[(775,800),(1534,1759),(793,1216),(1082,1479),(186,317)],False),('joint',[(775,800),(1534,1759),(793,1216),(1082,1479),(186,317)],True)]:
 R=rows(cuts)
 with open(f'../scratch-cache/histogram-count-{name}.in','w') as f:
  print(*[v for q in limits for v in q],file=f);print(len(R),file=f)
  for a,b in R:print(*a,b,file=f)
  print(*[2*K(6,i) for i in range(3,8)],100*K(6,0),file=f)
