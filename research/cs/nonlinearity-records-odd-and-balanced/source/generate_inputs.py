#!/usr/bin/env python3
"""Regenerate KY9 Walsh spectra and the five published-board near-witness cores.
Run from project root; outputs results/*.txt. PW spectra regenerated separately.
"""
import numpy as np
from ky11_odd_flip_certificate import SEEDS
from pathlib import Path
Path('results').mkdir(exist_ok=True)
def fwht(a):
 a=np.array(a,dtype=np.int32).copy();h=1
 while h<len(a):
  z=a.reshape(-1,2*h);l=z[:,:h].copy();r=z[:,h:].copy();z[:,:h]=l+r;z[:,h:]=l-r;h*=2
 return a
G=[np.array([1-2*int(b)for b in f'{int(s,16):0512b}'],dtype=np.int32)for s in SEEDS]
with open('results/ky9_spectra.txt','w')as f:
 for g in G:f.write(' '.join(map(str,fwht(g)))+'\n')
with open('results/ky11_cores.txt','w')as f:
 for a in [2,16,128,212,226]:
  g=G[2]*np.array([(-1)**((a&x).bit_count()&1)for x in range(512)]);g*=np.sign(g.sum());assert g.sum()==4
  b=np.concatenate([g,g,g,-g]);assert all(b[i]==1 for i in [0,1,8,211]);b[[0,1,8,211]]*=-1;W=fwht(b);assert W[0]==0 and max(abs(W))==64 and sum(abs(W)>60)==8
  f.write(' '.join(map(str,b))+'\n')
print('KY inputs regenerated')
