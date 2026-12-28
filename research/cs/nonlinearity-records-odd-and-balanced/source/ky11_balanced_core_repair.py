#!/usr/bin/env python3
"""Exact repair of published board near-witness: 4 positive flips, 8 violations."""
import numpy as np
from ky11_odd_flip_certificate import SEEDS
H=np.array([[(-1)**((u&x).bit_count()&1)for x in range(2048)]for u in range(2048)],dtype=np.int16)
f9=np.array([1-2*int(b)for b in f'{int(SEEDS[2],16):0512b}'],dtype=np.int16)
res=[];cores=[]
for a in [2,16,128,212,226]:
 g=f9*H[a,:512];g*=np.sign(g.sum());assert g.sum()==4
 b=np.concatenate([g,g,g,-g]);core=[0,1,8,211];assert np.all(b[core]==1);b[core]*=-1;W=H@b;assert W[0]==0 and max(abs(W))==64 and sum(abs(W)>60)==8
 # A repair of two flips needs both to correct all eight violation bins, one of each sign.
 J=np.flatnonzero(abs(W)>60);D=np.array([H[j]*b*np.sign(W[j])for j in J]);ok=np.flatnonzero(np.all(D==1,axis=0));p=[x for x in ok if b[x]==1];n=[x for x in ok if b[x]==-1]
 # Extra flips may undo core, fine: this is exact distance-2 search around core.
 print('core shift',a,'repair candidates',len(p),len(n),'pairs',len(p)*len(n))
 for x in p:
  z=W-2*H[:,x]*b[x]
  for y in n:
   w=z-2*H[:,y]*b[y]
   if max(abs(w))<=60:res.append((a,x,y))
print('solutions',res)
