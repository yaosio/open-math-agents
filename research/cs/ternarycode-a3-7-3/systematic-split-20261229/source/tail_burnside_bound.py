"""Rigorous orbit-count upper bounds: constrained identity term plus exact raw fixed points."""
from itertools import product,permutations
from collections import Counter,defaultdict
from math import log10
import json,time
T=list(product(range(3),repeat=4));ix={x:i for i,x in enumerate(T)};types=Counter()
for p in permutations(range(4)):
 for s in product([1,2],repeat=4):
  g=[ix[tuple(s[i]*x[p[i]]%3 for i in range(4))] for x in T]
  seen={0};C=[]
  for i in range(1,81):
   if i in seen:continue
   j=i;n=0
   while j not in seen:seen.add(j);j=g[j];n+=1
   C.append(n)
  types[tuple(sorted(C))]+=1
assert sum(types.values())==384
block=json.load(open('/tmp/a373-tail-fiber-count.json'));ball=json.load(open('/tmp/a373-tail-ball-count.json'));D={}
for cap in (2,3):
 # Exact total and per-t bounds of constrained patterns from either partition.
 A=block[str(cap)]['full_counts'];B=ball[str(cap)]['byfull'];identity={int(t):min(v,B[t]) for t,v in A.items()}
 N=defaultdict(int);rawN=defaultdict(int)
 for C,m in types.items():
  # cycle weight=n*cycle_length, anchor contributes cap and one full iff cap3.
  R={(cap,int(cap==3)):1}
  for j in C:
   S=defaultdict(int)
   for (k,t),u in R.items():
    for n in range(cap+1):
     if k+n*j<=100:S[k+n*j,t+(j if n==3 else 0)]+=u
   R=S
  for (k,t),u in R.items():
   if k==100:
    rawN[t]+=m*u
    if C!=(1,)*80:N[t]+=m*u
 U={t:(identity.get(t,0)+v)//384 for t,v in N.items()}
 for t,v in identity.items():
  if t not in U:U[t]=v//384
 total=sum(U.values());old=sum(identity.values());raw=sum(rawN.values())//384
 print('cap',cap,'group cycle types',len(types),'raw orbit log10',log10(raw),'constrained orbit log10',log10(total),'sym factor',old/total,flush=True)
 print('orbit upper by full',[(t,round(log10(v),3)) for t,v in sorted(U.items()) if v],flush=True)
 D[cap]=dict(total=total,byfull=U,identity=old,raworbits=raw)
json.dump(D,open('/tmp/a373-tail-burnside-bound.json','w'),indent=2)
