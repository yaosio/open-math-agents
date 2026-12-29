"""Enumerate small triple marginals for a5^7, one exceptional pair f5, F6=0.
All other pair marginals are N, all centered cubic mixed moments vanish.
"""
from itertools import product
from collections import Counter
def norm(v):a,b,c=v;return ((a-b)**2+(b-c)**2+(c-a)**2)//2
N=[[12 if i==0 or j==0 else 10 for j in range(3)] for i in range(3)]
# Pair row/col sums 36,32,32 and exactly f=5. Calculate last row/col by sums.
P=[]
for a,b,c,d in product(range(8,14),repeat=4):
 x=[a,b,36-a-b,c,d,32-c-d,36-a-c,32-b-d,32-(36-a-c)-(32-b-d)]
 if not all(8<=v<=13 for v in x):continue
 if 9*sum(v*v for v in x)-10000-4*16-4 != 30:continue
 if sum(i*j*x[3*i+j] for i in range(3) for j in range(3))%3:continue
 P.append(x)
print('exceptional pair arrays',len(P),P)
S=Counter()
for x in P:
 r=[q[:] for q in N];s=[q[:] for q in N];M=[];out=[]
 def dfs(j,ex,cub):
  if ex>4:return
  if j==9:
   if any(v for row in r+s for v in row):return
   if cub%3==0:out.append((ex//2,tuple(M)))
   return
  a,b=divmod(j,3);t=x[j];base=7*t-36
  for i in range(t+1):
   for k in range(t-i+1):
    w=(i,k,t-i-k);q=sum(v*v for v in w)-base
    if ex+q>4 or any(v>r[a][c] or v>s[b][c] for c,v in enumerate(w)):continue
    for c,v in enumerate(w):r[a][c]-=v;s[b][c]-=v
    if (b<2 or not any(r[a])) and (a<2 or not any(s[b])):
     M.append(w);dfs(j+1,ex+q,cub+sum(a*b*c*v for c,v in enumerate(w)));M.pop()
    for c,v in enumerate(w):r[a][c]+=v;s[b][c]+=v
 dfs(0,0,0);S.update(r for r,m in out);print('pair',x,'triple costs',Counter(r for r,m in out))
print('all triple costs',S)
