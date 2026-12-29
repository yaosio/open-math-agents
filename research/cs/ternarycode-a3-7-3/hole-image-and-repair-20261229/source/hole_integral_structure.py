"""Independently proposed by helper: integral image constraints of B=I+A.
Unimodular basis e0,d=e1+e2-2e0,e=e2-e0; J(e0)=3e0+d, J(d)=J(e)=0.
Fix positions occupied by e; m remaining positions form a Boolean-lattice
block with diagonal 3(m-|S|-2), unit upward edges. Rational kernel dimension
binom(m,2). Product of distinct nonzero eigenvalues annihilates the torsion
of the image cokernel: polynomial P(B) vanishes on rational image, P(0)
times integral image-saturation vector lies in the integer image.
Hence only 2,3,5 and exponents <=4,8,1 can occur. Prime-power elimination
below has exact cutoff beyond those bounds. This gives SNF invariants, not
an unrestricted packing bound.
"""
from collections import Counter
from math import comb
import numpy as np,itertools,pathlib,time
def vals(A,p,k):
 mod=p**k;A=np.array(A,dtype=np.int64)%mod;n=len(A);out=[]
 for i in range(n):
  M=A[i:,i:];v=0;mask=M%p!=0
  while not mask.any() and v<k-1:
   v+=1;mask=M%(p**(v+1))!=0
  if not mask.any():return out+[k]*(n-i)
  j,l=np.argwhere(mask)[0]+i;A[[i,j]]=A[[j,i]];A[:,[i,l]]=A[:,[l,i]]
  d=p**v;u=pow(int(A[i,i]//d),-1,mod//d);q=(A[i+1:,i]//d*u)%(mod//d)
  A[i+1:,i+1:]=(A[i+1:,i+1:]-q[:,None]*A[i,i+1:])%mod;out.append(v)
 return out
def snf():
 allv=[[],[],[]]
 for m in range(8):
  n=1<<m;A=np.zeros((n,n),np.int64)
  for z in range(n):
   A[z,z]=3*(m-z.bit_count()-2)
   for i in range(m):
    if not(z>>i&1):A[z|(1<<i),z]=1
  r=n-(comb(m,2) if m>=2 else 0);pp=[vals(A,p,k) for p,k in [(2,12),(3,12),(5,8)]]
  assert all(sum(v<k for v in a)==r for a,k in zip(pp,[12,12,8]))
  print(m,Counter([2**a*3**b*5**c for a,b,c in zip(*(z[:r] for z in pp))]+[0]*(n-r)))
  for dst,src in zip(allv,pp):dst.extend(src[:r]*comb(7,m))
 result=Counter([2**a*3**b*5**c for a,b,c in zip(*(sorted(z) for z in allv))]+[0]*(2187-len(allv[0])))
 assert result=={1:1093,2:301,6:72,18:35,36:1,108:12,540:1,0:672}
 print('full',result)
F=np.array(list(itertools.product(range(3),repeat=7)));C=np.array([[1,-1,0],[1,0,-1],[0,1,-1]])
def contrasts(v,I):
 a=v.reshape((3,)*7)
 for i in I:a=np.moveaxis(np.tensordot(C,a,axes=(1,i)),0,i)
 return a
def checkseed(seed):
 W=np.array([list(map(int,w)) for w in pathlib.Path(f'/tmp/a373-fiber-seed-orbseed-{seed}.txt').read_text().split()]);d=np.count_nonzero(F[:,None]!=W[None,:],axis=2);assert len(W)==99
 x=(d==0).any(axis=1).astype(int);h=(d>1).all(axis=1).astype(int);assert h.sum()==702
 X=contrasts(x,range(7));H=contrasts(h,range(7));assert np.all(H==6*X) and np.max(abs(X))<=8
 maxima=[np.max(abs(X)),0,0]
 for f in range(7):
  I=[i for i in range(7) if i!=f];X=contrasts(x,I);H=contrasts(h,I)
  assert np.all(3*H+H.sum(axis=f,keepdims=True)==18*X) and np.max(abs(X))<=4
  maxima[1]=max(maxima[1],np.max(abs(X)))
 for u,v in itertools.combinations(range(7),2):
  I=[i for i in range(7) if i not in (u,v)];X=contrasts(x,I);H=contrasts(h,I)
  T=X.sum(axis=(u,v),keepdims=True);L=3*H+H.sum(axis=u,keepdims=True)+H.sum(axis=v,keepdims=True)
  assert np.all(H.sum(axis=(u,v))==0) and np.all(L==18*X-2*T) and np.max(abs(X))<=2
  maxima[2]=max(maxima[2],np.max(abs(X)))
 print('seed',seed,'max contrast',maxima,'all identities verified')
if __name__=='__main__':
 t=time.monotonic();snf()
 for seed in (1,2,3):checkseed(seed)
 print('seconds',time.monotonic()-t)
