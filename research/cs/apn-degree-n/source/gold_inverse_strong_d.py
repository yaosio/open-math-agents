"""Exact checks for small odd dimensions of compositional inverses of Gold maps."""
from math import gcd
from time import perf_counter
POLY={3:0xb,5:0x25,7:0x83,9:0x211}
def run(n):
 q=1<<n;poly=POLY[n]
 def mul(a,b):
  out=0
  while b:
   if b&1:out^=a
   b>>=1;a<<=1
   if a&q:a^=poly
  return out
 def power(a,e):
  out=1
  while e:
   if e&1:out=mul(out,a)
   a=mul(a,a);e>>=1
  return out
 def trace(a):
  z=0
  for _ in range(n):z^=a;a=mul(a,a)
  assert z in (0,1)
  return z
 assert all(mul(a,power(a,q-2))==1 for a in range(1,q))
 H=[[a for a in range(q) if trace(a)==eps] for eps in (0,1)]
 full=(1<<q)-2
 for i in range(1,n):
  if gcd(i,n)!=1:continue
  r=1<<i
  F=[power(x,r+1) for x in range(q)]
  G=[0]*q
  assert len(set(F))==q
  for x,y in enumerate(F):G[y]=x
  for eps in (0,1):
   mask=0
   for a in H[0][1:]:
    row=[G[z]^G[z^a] for z in H[eps] if z<z^a]
    for j,v in enumerate(row):
     for w in row[:j]:mask|=1<<(v^w)
    if mask&full==full:break
   print('n',n,'i',i,'epsilon',eps,'covered',(mask&full).bit_count(),'of',q-1,flush=True)
   if n>=5:assert mask&full==full
if __name__=='__main__':
 import sys
 t=perf_counter()
 for n in map(int,sys.argv[1:] or [3,5,7]):run(n)
 print('elapsed',perf_counter()-t)
