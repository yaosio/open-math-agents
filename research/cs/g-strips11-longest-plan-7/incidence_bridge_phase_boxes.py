"""Phase-normalized boxes for direct-leaf residual topologies.
All k leaves must begin outward and activate inward, because otherwise
the early-trigger block bound with k-1 phases is <51. Outward resets,
if any, can be postponed after all core actions. Enumerate orders.
"""
from itertools import permutations
from pathlib import Path
from math import prod
import sys
def topo():
 f=open('incidence-bridge-residual.txt');n,N=map(int,next(f).split())
 for i in range(N):
  raw,L,b,c,W=map(int,next(f).split())
  for j in range(c):next(f)
  B=[list(map(int,next(f).split()))[1:]for j in range(b)]
  yield i,W,B
if __name__=='__main__':
 for i,W,B in topo():
  if i not in list(map(int,sys.argv[1:])):continue
  leaf=[b[0]for b in B if len(b)==1 and W>>(b[0]//2)&1]
  assert len(leaf)==W.bit_count() and len(leaf) in (1,2),(i,leaf,W)
  inner=[e^1 for e in leaf];mask=sum(1<<(e//2)for e in leaf);outbits=sum((e%2)<<(e//2)for e in leaf)
  source=f'incidence-bridge-boxes-{i}.txt'
  if not Path(source).exists():continue
  f=open(source);N=int(next(f));count=0;weight=0;out=open(f'incidence-bridge-phase-{i}.body','w')
  for _ in range(N):
   raw,g,l,h,k=map(int,next(f).split());starts=l+(h<<64);base=list(map(int,next(f).split()));D={}
   for j in range(k):
    e,z,*v=map(int,next(f).split());assert len(v)==z;D[e]=v
   starts&=sum(1<<s for s in range(128)if s&mask==outbits)
   if not starts:continue
   gp=(g&~mask)|(mask^outbits);r=(g^gp).bit_count();L=51-r;ok=True
   # Every leaf inward row is single core-literal guarded. If guard is
   # unconditional or another already inward flag, there is no core-move
   # phase before that event, and the remaining diameter/phase bound is <51.
   for e in leaf:
    p=e^1;required=(1<<p)if (g>>(e//2)&1)==e%2 else 0
    if e in D:D[e]=[x for x in D[e]if x==required]
    elif base[e]!=required:ok=False
    if p in D:D[p]=[x for x in D[p]if x.bit_count()==1 and not(x&sum(3<<(v*2)for v in range(7)if mask>>v&1))]
    elif base[p].bit_count()!=1 or base[p]&sum(3<<(v*2)for v in range(7)if mask>>v&1):ok=False
   if not ok or not all(D.values()):continue
   raw=prod(map(len,D.values()))
   for order in permutations(inner):
    patterns=[outbits];s=outbits
    for e in order:s^=1<<(e//2);patterns.append(s)
    allowed=sum(1<<s for s in range(128)if s&mask in patterns)
    print(raw,g,gp,L,starts&((1<<64)-1),starts>>64,allowed&((1<<64)-1),allowed>>64,sum(1<<e for e in leaf),len(D),file=out)
    print(*base,file=out)
    for e,v in D.items():print(e,len(v),*v,file=out)
    count+=1;weight+=raw
  out.close();print(i,'leaf outward signs',leaf,'orig boxes',N,'phase boxes',count,'raw sum',weight,flush=True)
  with open(f'incidence-bridge-phase-{i}.txt','w')as out,open(f'incidence-bridge-phase-{i}.body')as bf:
   print(count,file=out)
   for line in bf:out.write(line)
