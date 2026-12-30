from itertools import product
from random import Random
V=list(product(range(3),repeat=7));idx={v:i for i,v in enumerate(V)}
def add(a,b):return ((a[0]+b[0])%4,(a[1]+b[1])%4)
def mulw(a):return (-a[1]%4,(a[0]-a[1])%4)
def mulw2(a):return ((a[1]-a[0])%4,-a[0]%4)
def fft(A):
 A=A.copy()
 for j in range(7):
  for p in product(range(3),repeat=6):
   x,y,z=[idx[p[:j]+(v,)+p[j:]] for v in range(3)]
   a,b,c=A[x],A[y],A[z]
   A[x]=add(add(a,b),c);A[y]=add(add(a,mulw(b)),mulw2(c));A[z]=add(add(a,mulw2(b)),mulw(c))
 return A
M={0:[9,5,1],1:[0,8,4],3:[6,2,10]};rng=Random(373);tested=0
for trial in range(8):
 W=rng.sample(V,100);C=set(W);H=fft([(int(v in C),0) for v in V])
 S=[0]*8;R=[0]*8;Z=[0]*8;lb=[0]*8;lb2=[0]*8
 for i,a in enumerate(V):
  n=[0]*3
  for w in W:n[sum(x*y for x,y in zip(a,w))%3]+=1
  h=((n[0]-n[2])%4,(n[1]-n[2])%4)
  assert h==H[i]
  if not any(a) or next(v for v in a if v)==2:continue
  k=sum(bool(v) for v in a);q=(n[1]+n[2]-(n[1]-n[2])**2)%3
  norm=sum(n[j]**2 for j in range(3))-sum(n[j]*n[(j+1)%3] for j in range(3))
  assert norm%4==(h[0]**2-h[0]*h[1]+h[1]**2)%4
  f=(norm-1)//3;assert f%3==2*q%3 and norm%4 in M
  r={0:1,1:0,3:2}[norm%4];assert f%4==r and f>=M[norm%4][q]
  Z[k]+=r;S[k]+=6*f;R[k]+=2*q;lb[k]+=M[norm%4][q];lb2[k]+=([0,2,4] if norm%2 else [9,5,1])[q];tested+=1
 for k in range(1,8):
  assert S[k]%8==6*Z[k]%8 and S[k]%9==6*R[k]%9 and S[k]>=6*lb[k]
 if trial==0:print('illustrative random sample mod2',lb2[1:],'mod4',lb[1:])
print('exact mod4 Fourier/covariance identities checked',tested,'canonical coefficients')
