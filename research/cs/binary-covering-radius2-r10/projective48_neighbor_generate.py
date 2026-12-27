"""Regenerate exact projected-neighbor and marked-orbit solver input files."""
from pathlib import Path
import json
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
def scale(v,a):return sum(mul((v>>(2*i))&3,a)<<(2*i)for i in range(4))
def rep(v):return min(scale(v,a)for a in (1,2,3))
P=sorted({rep(v)for v in range(1,256)});I={x:i for i,x in enumerate(P)}
S=sorted({tuple(sorted(I[x]for x in r['projective']))for r in json.load(open('agent-projective48-22-root-classes.json'))})
with open('projective48-neighbor-input.txt','w')as f:
 print(len(S),file=f)
 for x in S:print(*x,file=f)
 for x in P:
  for y in P:
   print(*(I[rep(x^scale(y,a))]for a in (1,2,3)) if x!=y else (-1,-1,-1),file=f)
json.dump(P,open('projective48-neighbor-points.json','w'))
if Path('projective48-neighbors.txt').exists():
 def mapv(v,k):
  a=[(v>>(2*i))&3 for i in range(4)]
  if k==0:a[0],a[1]=a[1],a[0]
  elif k==1:a[0]=mul(a[0],2)
  elif k==2:a[0]^=a[1]
  elif k==3:a[2],a[3]=a[3],a[2]
  elif k==4:a[2]=mul(a[2],2)
  elif k==5:a[2]^=a[3]
  elif k==6:a=a[2:]+a[:2]
  elif k==7:a=[mul(x,x)for x in a]
  return I[rep(sum(x<<(2*i)for i,x in enumerate(a)))]
 with open('projective48-neighbor-orbit-input.txt','w')as f:
  for k in range(8):print(*(mapv(x,k)for x in P),file=f)
  A=[list(map(int,l.split()))for l in open('projective48-neighbors.txt')]
  print(len(A),file=f)
  for x in A:print(*x,file=f)
