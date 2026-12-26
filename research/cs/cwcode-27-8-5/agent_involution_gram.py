import itertools,math
from fractions import Fraction
def det(a):
 a=[list(map(int,r)) for r in a];n=len(a);p=1;sgn=1
 for k in range(n-1):
  if not a[k][k]:
   j=next((j for j in range(k+1,n) if a[j][k]),None)
   if j is None:return 0
   a[k],a[j]=a[j],a[k];sgn=-sgn
  v=a[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    t=a[i][j]*v-a[i][k]*a[k][j];assert t%p==0;a[i][j]=t//p
  for i in range(k+1,n):a[i][k]=0
  p=v
 return sgn*a[-1][-1]
def gram(n,edges,diag=None):
 a=[[0]*n for _ in range(n)]
 for i in range(n):a[i][i]=diag[i] if diag else 5
 for i,j,s in edges:a[i][j]=a[j][i]=s
 return det(a)
def cycle(n,s,off=0):
 return [(i+off,i+1+off,1) for i in range(n-1)]+[(off+n-1,off,s)]
def figure8(a,b,s,t):
 return cycle(a,s)+[(0,a,1)]+[(i,i+1,1) for i in range(a,a+b-2)]+[(a+b-2,0,t)]
def extras(n,m=3):
 # cover n vertices by cycles and isolated points
 yield (n,())
 for l in range(m,n+1):
  for i,tail in extras(n-l,l):
   for s in [-1,1]:yield i,((l,s),)+tail
solutions=[]
for i in range(3,12):
 for j in range(i,15-i):
  n=i+j-1
  if n>13:continue
  for s,t in itertools.product([-1,1],repeat=2):
   d=gram(n,figure8(i,j,s,t))
   for iso,cs in extras(13-n):
    v=d*5**iso
    for l,w in cs:v*=gram(l,cycle(l,w))
    if math.isqrt(v)**2==v:solutions.append((i,j,s,t,iso,cs,v))
print('figure8 square possibilities',len(solutions))
for sol in solutions: print(sol)
