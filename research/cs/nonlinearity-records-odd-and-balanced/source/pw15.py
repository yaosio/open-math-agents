#!/usr/bin/env python3
"""Reconstruct exact Patterson-Wiedemann spectrum from 11 Frobenius orbits of exponent mod151.
Source: ePrint 2003/176; field polynomial x^15+x+1. Verify known max216 and signed histogram.
"""
import numpy as np,itertools
N=1<<15
def fwht(a):
 a=np.array(a,dtype=np.int32).copy();h=1
 while h<len(a):
  z=a.reshape(-1,2*h);l=z[:,:h].copy();r=z[:,h:].copy();z[:,:h]=l+r;z[:,h:]=l-r;h*=2
 return a
powers=[];x=1
for i in range(N-1):
 powers.append(x);x<<=1
 if x&N:x^=N+3
assert x==1 and len(set(powers))==N-1
seen=set();O=[]
for i in range(151):
 if i in seen:continue
 j=i;o=set()
 while j not in o:o.add(j);j=j*2%151
 seen|=o;O.append(o)
assert len(O)==11
I=np.zeros((11,N),dtype=np.int32)
for j,o in enumerate(O):I[j,[x for i,x in enumerate(powers)if i%151 in o]]=1
S=np.stack([fwht(a)for a in I]);base=np.zeros(N,dtype=np.int32);base[0]=N
out=[]
for mask in range(1<<11):
 if sum(I[j].sum()for j in range(11)if mask>>j&1)not in [16492,16275,16364,16300,16428]:continue
 f=1-2*sum(I[j]for j in range(11)if mask>>j&1);W=fwht(f)
 if max(abs(W))<=216:
  print(hex(mask),dict(zip(*np.unique(W,return_counts=True))),flush=True);out.append((mask,W,f))
np.save('results/pw15_w.npy',np.stack([x[1]for x in out]));np.save('results/pw15_f.npy',np.stack([x[2]for x in out]));print('PW seeds',len(out))
