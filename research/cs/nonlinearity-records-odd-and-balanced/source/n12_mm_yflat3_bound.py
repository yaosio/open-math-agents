#!/usr/bin/env python3
"""Necessary energy bounds for MM support inside affine 3-flat (8 fibers).
Outside rows have all eight |Walsh|≤4. Enumerate only small spectrum profiles,
then ignore their order as a safe relaxation. Inside row C+4 nonnegative,
so all |h_i| ≤ s_center+4 and h_i ≡ s_i (mod 2).
"""
import numpy as np
from itertools import product
from collections import defaultdict
H=np.array([[(-1)**((v&y).bit_count()&1) for y in range(8)]for v in range(8)],dtype=np.int16)
A=np.array(list(product(range(-4,5,2),repeat=8)),dtype=np.int16)
B=A@H;B=np.abs(B[np.all(B%8==0,axis=1)]//8)
outer=defaultdict(set)
for h in B:
 t=tuple(sorted((int(x) for x in h if x%2),reverse=True));u=tuple(sorted((int(x) for x in h if x%2==0),reverse=True));outer[len(t)].add((t,u,sum(int(x*x)for x in h)))
print('outside normalized profiles', {k:len(v) for k,v in outer.items()})

def partitions(n,top,l):
 if not l:
  if not n:yield ()
  return
 for k in range(min(n,top),-1,-1):
  if n-k>k*(l-1):continue
  for q in partitions(n-k,k,l-1):yield (k,)+q
S=[]
for s in partitions(32,32,8):
 o=[x for x in s if x%2];e=[x for x in s if x%2==0];X=max((z for a,b,z in outer[len(o)] if all(x>=y for x,y in zip(o,a)) and all(x>=y for x,y in zip(e,b))),default=-1)
 if X<0: continue
 Y=[]
 for k in s:
  # max absolute h_i under h_i<=s_i and h_i<=s_center+4 with parity
  h=[min(x,k+4)-((min(x,k+4)^x)&1) for x in s]
  Y.append(sum(x*x for x in h))
 E=56*X+sum(Y)
 if E>=2048:S.append((s,X,Y,E))
print('survivors',len(S),'max',max(x[-1] for x in S));print(*S[:20],sep='\n')
import json
json.dump(S,open('results/n12_yflat3_profiles.json','w'))
