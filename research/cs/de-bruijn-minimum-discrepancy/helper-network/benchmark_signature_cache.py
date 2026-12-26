"""Apples-to-apples benchmark: cache pure affine orbit signatures
recomputed for every palette collision test. Same exact rational tests,
clear feasibility cache before each run, compare every boolean result.
"""
import affine_orbit_conflict as M
from affine_containment import cv
from collections import defaultdict
from functools import lru_cache
import json,time,random
R=random.Random(258)
S=[]
for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json','boundary-halo-attached-7.json','root-halo-attached-7.json'):
 for p in json.load(open(f)):
  S.extend(cv(s)for s in (p[1::2]if 'canonical' in f else p[1:-1]))
for stem,k,p in json.load(open('merged-fullnohead-exception-attached-7.json')):S.extend(cv(s)for s in p[2:-1])
S=list(set(S));I=defaultdict(list)
for s in S:I[M.signature(s)[0]].append(s)
keys=[k for k,Q in I.items()if len(Q)>=2];P=[]
for _ in range(15000):
 Q=I[R.choice(keys)];a,b=R.sample(Q,2);P.append((a,b))
print('families',len(S),'pairs',len(P),flush=True)
M.possible.cache_clear();t=time.monotonic();A=[M.may_collide(a,b)for a,b in P];a=time.monotonic()-t
M.possible.cache_clear();M.signature=lru_cache(maxsize=200000)(M.signature);M.gap=lru_cache(maxsize=200000)(M.gap);t=time.monotonic();B=[M.may_collide(x,y)for x,y in P];b=time.monotonic()-t
assert A==B;print('baseline',round(a,4),'cached',round(b,4),'speedup',round(a/b,3),'all match',sum(A),'signature',M.signature.cache_info(),flush=True)
