#!/usr/bin/env python3
"""Re-express exact PW spectra under the nondegenerate trace pairing."""
import numpy as np
W=np.load('results/pw15_w.npy');N=1<<15
trace=np.zeros(N,dtype=np.int8)
def mul(a,b):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&N:a^=N+3
 return z
for x in range(N):
 z=x;a=x
 for i in range(14):a=mul(a,a);z^=a
 assert z in (0,1);trace[x]=z
index=np.zeros(N,dtype=np.int32)
for x in range(N):
 y=x
 for i in range(15):
  index[x]|=int(trace[y])<<i;y<<=1
  if y&N:y^=N+3
assert len(set(index.tolist()))==N
W=W[:,index];assert all(np.max(abs(w))==216 for w in W)
powers=[];x=1
for i in range(N-1):powers.append(x);x<<=1;x^=(N+3) if x&N else 0
seen=set();reps=[];orbits=[]
for i in range(151):
 if i in seen:continue
 reps.append(powers[i]);j=i;orb=set()
 while j not in orb:orb.add(j);j=2*j%151
 seen|=orb;orbits.append(orb)
assert len(reps)==11
for orb in orbits:
 pts=[x for i,x in enumerate(powers)if i%151 in orb]
 assert all(len(set(w[pts].tolist()))==1 for w in W)
with open('results/pw15_field_spectrum.txt','w')as f:
 f.write(str(len(W))+'\n'+' '.join(map(str,reps))+'\n')
 for w in W:f.write(' '.join(map(str,w))+'\n')
print('PW trace spectra regenerated')
