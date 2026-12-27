from math import comb
from itertools import product
# max number of nonzero directions for m_i in1..8, sum120, fixed sum squares.
dp=[{} for _ in range(121)];dp[0][0]=0
for a in range(1,121):
 for m in range(1,min(8,a)+1):
  for q,d in dp[a-m].items():
   k=q+m*m;dp[a][k]=max(dp[a].get(k,-1),d+1)
def K(n,k,w):return sum((-1)**j*comb(w,j)*comb(n-w,k-j) for j in range(max(0,k-(n-w)),min(k,w)+1))
forms={}
for r in [5,6,7,8]:
 L=1<<(8-r);x4=L-1
 fs=[]
 for x3 in range(0,(240-16*x4)//9+1,L):
  for x2 in range(0,(240-16*x4-9*x3)//4+1,L):
   x1=240-16*x4-9*x3-4*x2
   if x1%L:continue
   s=x1+x2+x3+x4
   if s>255:continue
   x0=255-s
   if x0%L:continue
   # affine evaluation code length16 dimension r+1. ± copies for each nontriv rank-r char.
   ok=True
   for k in range(17):
    v=K(16,k,0)+K(16,k,16)
    for i,x in enumerate([x0,x1,x2,x3]):
     v+=(x//L)*(K(16,k,8-2*i)+K(16,k,8+2*i))
    if v<0 or v%(2**(r+1)):ok=False;break
   if not ok:continue
   p=x1+16*x2+81*x3+256*x4
   if p%4 or p//4 not in dp[120]:continue
   d=min((1<<r)-1,dp[120][p//4])
   fs.append((s,d,x1,x2,x3,x4))
 forms[r]=fs
 print(r,len(fs),'min support',min(x[0] for x in fs),'max d',max(x[1] for x in fs))
for r,q in product([6,7],repeat=2):
 survivors=[]
 for a,b,c in product(forms[8],forms[r],forms[q]):
  if a[0]+b[0]+c[0]<=255 and a[1]+b[1]+c[1]>=239:
   survivors.append((a,b,c))
 print('ranks',8,r,q,'survivors',len(survivors),'sample',survivors[:3])
