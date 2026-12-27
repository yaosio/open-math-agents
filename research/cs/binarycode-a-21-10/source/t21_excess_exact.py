from itertools import combinations
from math import isqrt
from pathlib import Path
from collections import Counter
from sys import argv
# Exact integer determinant, no modular filtering or floating point.
def det(M):
 a=[r[:]for r in M];n=len(a);p=1;sgn=1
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
for T in map(int,argv[1:]):
 cnt=Counter();sq=[]
 for g in Path(f'/tmp/a21-t21-Z{T}.g6').read_text().splitlines():
  cnt['all']+=1;n=ord(g[0])-63;deg=[0]*21;M=[[-1]*21 for _ in range(21)];k=0
  for i in range(21):M[i][i]=20
  for j in range(1,n):
   for i in range(j):
    if (ord(g[1+k//6])-63)>>(5-k%6)&1:deg[i]+=1;deg[j]+=1;M[i][j]=M[j][i]=1
    k+=1
  assert sum(deg)==2*T and all(deg[i]>0 for i in range(n))
  if sum(d%2 for d in deg)!=(21-T if T%2 else T)or sum(d*d for d in deg)<T*(21-T):continue
  cnt['degreePass']+=1;D=det(M)
  if D>0 and isqrt(D)**2==D:sq.append(g);cnt['square']+=1
 print('T',T,dict(cnt),'square graphs',sq)
