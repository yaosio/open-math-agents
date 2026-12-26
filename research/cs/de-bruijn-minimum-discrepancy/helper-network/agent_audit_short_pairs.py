"""Independent exact short-period recurrence feasibility controls."""
from itertools import product
from math import gcd
from collections import Counter
def F(w,k):return w[1:]+((w[0]+1)%k,)
def R(z,q):return tuple(z[(i-q)%len(z)]for i in range(len(z)))
def safe(w,z,k):
 n=len(w);c=Counter(w);h=[c[i]+z[i]for i in range(k)]
 if sum(z)!=k or min(z)<0 or max(h)>n:return False
 return all(l<=sum(h[(i+j)%k]for j in range(l))<=n+l for l in range(2,k-1)for i in range(k))
def compose(n,k):
 if k==0:
  if n==0:yield ()
  return
 for x in range(n+1):
  for y in compose(n-x,k-1):yield (x,)+y
def solve(k,r,b):
 a=k-5;c=pow(r,-1,k);d=tuple(int(i==(a+1)%k)-int(i==(b+1)%k)for i in range(k))
 rhs=tuple(x-y for x,y in zip(R(d,-1),d));s=c+1
 Z=[None]*k;cycles=[]
 for i in range(k):
  if Z[i] is not None:continue
  Z[i]=0;L=[i];j=(i+s)%k
  while j!=i:
   # Z(prev)-Z(prev+s)=rhs(prev)
   Z[j]=Z[L[-1]]-rhs[L[-1]];L.append(j);j=(j+s)%k
  if Z[L[-1]]-rhs[L[-1]]!=Z[i]:return []
  m=min(Z[j]for j in L)
  for j in L:Z[j]-=m
  cycles.append(L)
 base=sum(Z);l=len(cycles[0]);res=[]
 if base>k or (k-base)%l:return []
 for offsets in compose((k-base)//l,len(cycles)):
  z=list(Z)
  for off,L in zip(offsets,cycles):
   for j in L:z[j]+=off
  z=tuple(z);y=tuple(x+v for x,v in zip(R(z,-c),d))
  assert tuple(x-v for x,v in zip(R(y,-1),d))==z
  if min(y)<0:continue
  X=tuple((a+j*c)%k for j in range(r));Y=(b,)+X[1:]
  if not safe(F(X,k),z,k):continue
  yes=True;w=Y
  for j in range(r):
   w=F(w,k)
   if not safe(w,y,k):yes=False;break
  if yes:res.append((z,y))
 return res
D=[]
for k in range(6,25):
 a=k-5
 for r in range(2,a+2):
  if gcd(k,r)!=1:continue
  c=pow(r,-1,k)
  if any((a+j*c)%k>a for j in range(r)):continue
  for b in range(a+1,k):
   S=solve(k,r,b)
   if S:D.append((k,r,b));print(k,r,b,'solutions',len(S),S[0])
assert D==[(9,2,7),(11,2,10),(13,3,11),(16,3,15),(17,4,15),(21,4,20),(21,5,19)],D
