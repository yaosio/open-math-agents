"""Check removal-of-one-literal test against full truth-mask inclusion."""
from random import Random
from collections import defaultdict
r=Random(919);N=64;T=[sum(1<<x for x in range(N)if x>>(p//2)&1==p%2)for p in range(12)]
Z=[];deletes=[]
for z in range(729):
 t=z;p=1;a=0;s=[]
 for i in range(6):
  q=t%3;t//=3
  if q:a|=T[2*i+q-1];s.append(z-q*p)
  p*=3
 Z.append(a);deletes.append(s)
Z.append((1<<64)-1)
for _ in range(150):
 c=r.randrange(1,30);labels=[r.randrange(c)for x in range(N)]
 def project(m):
  k=0
  while m:
   b=m&-m;m-=b;k|=1<<labels[b.bit_length()-1]
  return k
 P=[project(m)for m in Z];A=defaultdict(list)
 for k,m in zip(P,Z):A[k].append(m)
 expected={}
 for k,v in A.items():
  keep=[]
  for x in sorted(v,key=int.bit_count):
   if not any(x&y==y for y in keep):keep.append(x)
  expected[k]=set(keep)
 found=defaultdict(set)
 for z,m in enumerate(Z[:-1]):
  if all(P[q]!=P[z]for q in deletes[z]):found[P[z]].add(m)
 if not found[P[-1]]:found[P[-1]].add(Z[-1])
 assert expected==found
print('PASS 150 random quotient partitions; 109500 guard functions checked')
