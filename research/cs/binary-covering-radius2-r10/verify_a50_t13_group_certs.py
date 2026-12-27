# Independent verifier: enumerate sorted counts by choosing bar positions,
# derive Fourier options from the defining integer equations, and evaluate
# inverse Walsh by explicit sign matrices (not butterfly).
import json,itertools as it, math
from collections import Counter
import numpy as np
C=json.load(open("a50-t13-group-certs.json"))
expected=set()
for bars in it.combinations(range(20),7):
 c=tuple(b-a-1 for a,b in zip((-1,)+bars,bars+(20,)))
 if c[0]>1:continue
 if any((w:=sum(c[i] for i in range(1,8) if (i&v).bit_count()&1))<4 or w%2 for v in range(1,8)):continue
 z=c[0];gs=tuple(sorted((a for a in c[1:] if a),reverse=True))
 for bits in it.product(*(range(2) if s==2 else range(1) for s in gs)):
  if sum(bits)<=2:expected.add((z,gs,bits))
assert len(C)==len(expected)
@__import__('functools').lru_cache(None)
def direct(sig):
 n=len(sig)
 if n==1:return (np.array([[34]],dtype=np.int32),1)
 m=n//2
 prev, prevchecks=direct(sig[:m])
 if len(prev)==0:return np.empty((0,n),dtype=np.int32),0
 mat=np.array([[1-2*((i&j).bit_count()&1) for j in range(m)] for i in range(m)],dtype=np.int32)
 views=[]
 total=math.prod(map(len,sig[m:]))
 # Direct enumeration of every possible coefficient vector, in batches.
 for first in range(0,total,65536):
  ids=np.arange(first,min(first+65536,total),dtype=np.int64)
  co=np.empty((len(ids),m),dtype=np.int32)
  for i,o in enumerate(sig[m:]):
   co[:,i]=np.asarray(o)[ids%len(o)];ids//=len(o)
  k=co@mat
  for h in prev:
   # hplus=(m*h+k)/(2*m), hminus=(m*h-k)/(2*m).
   t=m*h
   ok=((np.abs(k)<=t)&((k+t)%(2*m)==0)).all(axis=1)
   if ok.any():
    b=k[ok];views.extend(np.concatenate(((t+b)//(2*m),(t-b)//(2*m)),axis=1))
 return np.array(views,dtype=np.int32).reshape(-1,n),total
tally=Counter();tested=0
for cert in C:
 z,gs,bits=cert['zero'],tuple(cert['groups']),tuple(cert['bits'])
 expected.remove((z,gs,bits))
 pos=z;g=z;allowed={1} if z else set()
 for s,bit in zip(gs,bits):
  if bit:g|=1<<pos
  allowed.update((1<<a)|(1<<b) for a,b in it.combinations(range(pos,pos+s),2))
  pos+=s
 vectors=[0]
 for e in cert['basis']:
  assert e in allowed and e not in vectors
  vectors += [e^v for v in vectors]
 assert 8191 not in vectors
 sig=[(34,)]
 for u in vectors[1:]:
  x=13-2*u.bit_count(); gamma=(u&g).bit_count()%2
  o=[]
  for w in range(0,17,2):
   if w%4 != (0 if gamma else 2):continue
   for r in range(-34,35,2):
    if w*w-2*x*x==46+2*r:o.append(r)
  sig.append(tuple(o))
 h,total=direct(tuple(sig));assert len(h)==0,cert
 tally[len(cert['basis'])]+=1;tested+=total
assert not expected
print('PASS',sum(tally.values()),'certificates',dict(tally),'coefficient-vector trials (with reuse)',tested,'distinct cache',direct.cache_info())
