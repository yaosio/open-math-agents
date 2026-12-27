# T=10 star excess graph. Necessary A (10x10 symmetric zero-diagonal
# +/-1 row sums1) and balanced Q satisfy QQ^T=21I-2J-A².
from pathlib import Path
from math import isqrt
from itertools import combinations
from collections import Counter
def det(M):
 a=[list(r)for r in M];n=len(a);p=1;sgn=1
 for i in range(n-1):
  z=next((j for j in range(i,n)if a[j][i]),None)
  if z is None:return 0
  if z!=i:a[i],a[z]=a[z],a[i];sgn=-sgn
  v=a[i][i]
  for j in range(i+1,n):
   for k in range(i+1,n):
    a[j][k],r=divmod(v*a[j][k]-a[j][i]*a[i][k],p);assert r==0
  p=v
 return sgn*a[-1][-1]
def parse(g):
 n=ord(g[0])-63;A=[[int(i!=j)for j in range(n)]for i in range(n)];k=0
 for j in range(1,n):
  for i in range(j):
   if ((ord(g[1+k//6])-63)>>(5-k%6))&1:A[i][j]=A[j][i]=-1
   k+=1
 return A
cnt=Counter();surv=[]
for idx,g in enumerate(Path('/tmp/a21-t21-star-A.g6').read_text().splitlines()):
 A=parse(g);assert all(sum(r)==1 for r in A)
 H=[[(21 if i==j else 0)-2-sum(A[i][k]*A[j][k]for k in range(10))for j in range(10)]for i in range(10)]
 assert all(sum(r)==0 for r in H)and all(H[i][i]==10 for i in range(10))
 # All principal minors must nonnegative. This costs only 1023 small dets.
 bad=False
 for k in range(2,10):
  for I in combinations(range(10),k):
   d=det([[H[i][j]for j in I]for i in I])
   if d<0:bad=True;break
  if bad:break
 if bad:cnt['nonPSD']+=1;continue
 d=det([r[:9]for r in H[:9]])
 if d:
  # Every 9x9 Q cofactor equal up to sign, so Cauchy-Binet =10*c².
  if d%10 or isqrt(d//10)**2!=d//10 or isqrt(d//10)%256:
   cnt['cofactor']+=1;continue
 cnt['survive']+=1;surv.append((idx,d,g))
print('counts',cnt,'survivors',surv)
