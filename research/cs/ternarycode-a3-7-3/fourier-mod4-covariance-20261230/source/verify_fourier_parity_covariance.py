from itertools import product
from random import Random
V=list(product(range(3),repeat=7));idx={v:i for i,v in enumerate(V)}
def mulw(z):return (z>>1)+2*((z&1)^(z>>1))
def mulw2(z):return ((z&1)^(z>>1))+2*(z&1)
def fft(A):
 A=A.copy()
 for j in range(7):
  for p in product(range(3),repeat=6):
   x,y,z=[idx[p[:j]+(v,)+p[j:]] for v in range(3)]
   a,b,c=A[x],A[y],A[z]
   A[x]=a^b^c;A[y]=a^mulw(b)^mulw2(c);A[z]=a^mulw2(b)^mulw(c)
 return A
M=[[0,2,4],[9,5,1]];rng=Random(373);tested=0
for trial in range(8):
 W=rng.sample(V,100);A=[int(v in set(W)) for v in V];H=fft(A)
 S=[0]*8;R=[0]*8;Z=[0]*8;lb=[0]*8;old=[0]*8
 for i,a in enumerate(V):
  n=[0]*3
  for w in W:n[sum(x*y for x,y in zip(a,w))%3]+=1
  h=(n[0]&1)^((n[1]&1)*2)^((n[2]&1)*3)
  assert h==H[i]
  if not any(a) or next(v for v in a if v)==2:continue
  k=sum(bool(v) for v in a);z=int(not h);q=(n[1]+n[2]-(n[1]-n[2])**2)%3
  norm=sum(n[j]**2 for j in range(3))-sum(n[j]*n[(j+1)%3] for j in range(3))
  assert (norm-1)%3==0;f=(norm-1)//3
  assert f%3==(2*q)%3 and f%2==z
  if z:assert f%4==1
  assert f>=M[z][q]
  S[k]+=6*f;R[k]+=2*q;Z[k]+=z;lb[k]+=M[z][q];old[k]+=(0,2,1)[q];tested+=1
 for k in range(1,8):
  assert S[k]%4==2*(Z[k]%2) and S[k]%9==6*R[k]%9 and S[k]>=6*lb[k]
 if trial==0:print('illustrative random sample old',old[1:],'new',lb[1:])
print('exact Fourier parity/covariance identities checked',tested,'canonical coefficients')
