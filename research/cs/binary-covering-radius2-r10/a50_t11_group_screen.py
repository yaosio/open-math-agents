from itertools import product,combinations
from collections import Counter
from functools import lru_cache
import json
from a50_t13_group_screen import compositions,rank
N=11; M=82
opts={}
for k in range(6):
 for g in range(2):
  x=11-2*k
  opts[k,g]=tuple((w*w-2*x*x-46)//2 for w in range(0,17,2) if w%4==(0 if g else 2) and abs((w*w-2*x*x-46)//2)<=M)
@lru_cache(None)
def feasible(sig):
 if len(sig)==1:return [(M,)]
 old=feasible(sig[:len(sig)//2]); half=len(sig)//2
 if not old:return []
 ans=[]
 for h in old:
  layers=[[(x,) for x in choices] for choices in sig[half:]]
  step=1
  while step<half:
   bound=[sum(h[j::(2*step)]) for j in range(2*step)]
   nxt=[]
   for i in range(0,len(layers),2):
    out=[]
    for a in layers[i]:
     for b in layers[i+1]:
      c=tuple(x+y for x,y in zip(a,b))+tuple(x-y for x,y in zip(a,b))
      if all(abs(x)<=2*y and (x-2*y)%4==0 for x,y in zip(c,bound)):out.append(tuple(x//2 for x in c))
    nxt.append(out)
   layers=nxt;step*=2
   if any(not xs for xs in layers):break
  if step==half:
   for b in layers[0]:
    if all(abs(x)<=y and (x-y)%2==0 for x,y in zip(b,h)):ans.append(tuple((y+x)//2 for x,y in zip(b,h))+tuple((y-x)//2 for x,y in zip(b,h)))
 return ans
def sig(basis,gamma):
 v=[0]
 for w in basis:v += [x^w for x in v]
 return ((M,),)+tuple(opts[min((x&2047).bit_count(),N-(x&2047).bit_count()),(x&gamma).bit_count()%2] for x in v[1:])
