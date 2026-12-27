"""Fast quotient support classification via affine generator orbits.
Enumerate at most C(16,k) actual support masks, not all ordered affine bases per normalized support.
"""
from itertools import combinations
from time import monotonic
D=range(16);BASIS=(0,1,2,4,8);BM=sum(1<<x for x in BASIS)
# Translations by basis and elementary shears generate AGL(4,2).
GEN=[[x^(1<<i)for x in D]for i in range(4)]+[[x^((x>>j&1)<<i)for x in D]for i in range(4)for j in range(4)if i!=j]
LUT=[]
for g in GEN:
 small=[];large=[]
 for b in range(256):
  small.append(sum(1<<g[i]for i in range(8)if b>>i&1));large.append(sum(1<<g[i+8]for i in range(8)if b>>i&1))
 LUT.append((small,large))
def canon(k):
 S={sum(1<<x for x in C)for C in combinations(D,k)};out=[];num=0
 while S:
  x=S.pop();Q=[x];best=None;count=0
  for v in Q:
   if v&BM==BM:
    c=tuple(i for i in D if v>>i&1)
    if best is None or c<best:best=c
   for u,w in LUT:
    y=u[v&255]|w[v>>8]
    if y in S:S.remove(y);Q.append(y)
  num+=1
  if best is not None:out.append((best,len(Q)))
 return sorted(out),num
if __name__=='__main__':
 from quotient_profiles_general import classes
 for k in range(6,17):
  t=monotonic();Q,n=canon(k);print(k,'all orbits',n,'full rank',len(Q),'masks',sum(x[1]for x in Q),'secs',round(monotonic()-t,5),flush=True)
  if k<=8:assert [s for s,n in Q]==classes(k)
