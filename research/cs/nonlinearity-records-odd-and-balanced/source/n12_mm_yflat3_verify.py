#!/usr/bin/env python3
"""Independent vectorized exact enumeration of the 330 affine patterns.
Rebuild all signed local vectors with fixed parity (no branch pruning or sign normalization).
Uses NumPy integer arithmetic only. Rebuild profile list separately with n12_mm_yflat3_bound.py,
then orbit list with n12_yflat3_orbits.py.
"""
import numpy as np
from itertools import product
from pathlib import Path
H=np.array([[(-1)**((v&y).bit_count()&1) for y in range(8)]for v in range(8)],dtype=np.int16)
F=[]
for line in Path('results/n12_yflat3_orbits.txt').read_text().splitlines():
 s=tuple(map(int,line.split()));F.append((s[:8],s[8]))
assert len(F)==330
surv=[]
for s,X in F:
 # Any sign vector is included, all h_j absolute <=s_j and same parity.
 # Build only half under global sign, for each center absolute sign is positive except empty.
 h=np.stack(np.meshgrid(*(np.arange(-v,v+1,2,dtype=np.int16)for v in s),indexing='ij'),-1).reshape(-1,8)
 W=h@H;E=(h*h).sum(axis=1)
 X0=int(E[np.max(np.abs(W),axis=1)<=4].max(initial=-1));assert X0<=X
 M=[]; patterns=[]
 for j,t in enumerate(s):
  ok=(h[:,j]==t)&(np.min(W*H[j],axis=1)>=-4)
  m=int(E[ok].max(initial=-1));M.append(m)
  if m>=0:patterns.append(set(tuple(map(int,x))for x in np.abs(h[ok&(E==m)])))
 if min(M)>=0 and 56*X0+sum(M)>=2048:
  surv.append((s,X0,M));assert 56*X0+sum(M)==2048
  print('sole energy-equality pattern',s,'outside',X0,'inside',M)
  assert all(len(p)==1 for p in patterns)
  p=[next(iter(p))for p in patterns]
  for j,t in enumerate(s):
   if t==6:
    assert sum(x[j]==6 for x in p)==7
    # Outside Walsh max <=4 means each individual |h_j|≤4.
    # Thus exactly 7 characters attain magnitude6, impossible (such characters annihilate all differences).
    print('fiber',j,'exactly 7 maximal characters, contradiction')
assert surv==[((2,2,2,6,2,6,6,6),16,[128,128,128,160,128,160,160,160])],surv
print('PASS all 330 normalized profiles, no minimal flip set supported in affine 3-flat')
