"""Exact finite controls for inverse strong D-property; scale hyperplane to Tr(x)=epsilon.
Check all directions without enumerating four point planes independently.
"""
from collections import Counter
from time import perf_counter
# known irreducibles, also independently verify field multiplicative inverses below.
POLY={3:0xb,4:0x13,5:0x25,6:0x43,7:0x83,8:0x11b,9:0x211,10:0x409}
def check(n):
 q=1<<n;mask=q-1;poly=POLY[n]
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
 inv=[0]+[power(a,q-2) for a in range(1,q)]
 assert all(mul(a,inv[a])==1 for a in range(1,q))
 def trace(a):
  s=0
  for _ in range(n):s^=a;a=mul(a,a)
  assert s in (0,1)
  return s
 H=[[a for a in range(q) if trace(a)==e] for e in (0,1)]
 full=(1<<q)-2
 for eps in (0,1):
  union=0;hist=Counter()
  for a in H[0][1:]:
   row=[inv[x]^inv[x^a] for x in H[eps] if x<x^a]
   colors=0
   for i,u in enumerate(row):
    for v in row[:i]:colors|=1<<(u^v)
   union|=colors;hist[(colors&full).bit_count()]+=1
  print(n,eps,"union colors",(union&full).bit_count(),"of",q-1,"fixed-direction colors histogram",dict(sorted(hist.items())),flush=True)
  if n>=5:assert union&full==full
  if n>=9:assert hist==Counter({q-1:q//2-1})
if __name__=='__main__':
 import sys
 t=perf_counter()
 for n in map(int,sys.argv[1:] or [3,5,7,9]):check(n)
 print('elapsed',perf_counter()-t)
