#!/usr/bin/env python3
"""Any linear eight-fiber and nonlinear graph f, find two compatible nonlinear companions g,h
whose mutual sum covers at least48. Normalize f by shearing and output GL."""
from itertools import product,combinations
import collections,time,json
from pathlib import Path
def dif(P):return sum(1<<d for d in {x^y for x,y in combinations(P,2)})
def canonical(P):return min(tuple(sorted(x^p for x in P)) for p in P)
def canon_values(vals):
 # First independent residual value mapped to next basis vector; existing spans mapped uniquely.
 mp={0:0};r=0;out=[]
 for v in vals:
  if v not in mp:
   mp.update({x^v:y^(1<<r) for x,y in list(mp.items())});r+=1
  out.append(mp[v])
 return tuple(out)
rest=[3,5,6,7]
t=time.time(); forms=sorted(set(canon_values(v) for v in product(range(8),repeat=4))-{(0,0,0,0)})
print('forms',len(forms),flush=True)
hist=collections.Counter();found=[]
for m in forms:
 f=[0]*8
 for i,x in enumerate(rest):f[x]=m[i]
 F=tuple(x+8*f[x] for x in range(8));fd=dif(F);C={}
 def rec(x,T,gd):
  if x==8:
   if gd.bit_count()>7:C[canonical(T)]=gd
   return
  for y in range(8):
   p=x+8*y;ds=[p^q for q in T]
   if any(fd>>d&1 for d in ds):continue
   new=gd
   for d in ds:new|=1<<d
   rec(x+1,T+[p],new)
 rec(1,[0],0)
 candidates=list(C.items());ncomp=0;maxcross=0
 for (g,gd),(h,hd) in combinations(candidates,2):
  cross=len({x^y for x in g for y in h});maxcross=max(maxcross,cross)
  if cross>=48:ncomp+=1;found.append((F,g,h,cross))
 hist[fd.bit_count(),len(C),maxcross]+=1
 print(m,'fd',fd.bit_count(),'g',len(C),'maxcross',maxcross,'companions',ncomp,flush=True)
print('summary',hist,'found',len(found),'secs',time.time()-t,flush=True)
json.dump(found,open('radius2/agent-seven-one-linear-all-found.json','w'))
