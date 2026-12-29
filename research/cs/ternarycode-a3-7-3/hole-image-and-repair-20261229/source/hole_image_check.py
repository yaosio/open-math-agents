"""Exact algebraic membership of a binary hole pattern in the integer image
of B=I+A. This is necessary but not sufficient for a binary center vector.
Tensor basis: e0,d=e1+e2-2e0,e=e2-e0 (det 1). Rational compatibility
is weight-five contrast sum zero; modular compatibility at 2,3,5 with
cutoff above the exact torsion exponent suffices for the integral image.
"""
import numpy as np,itertools,random,time
from math import comb
from hole_integral_structure import F,contrasts
from hole_parity_cuts import N
from hole_mod3_cuts import D2
from pathlib import Path
Ti=np.array([[1,1,1],[0,1,0],[0,-1,1]],dtype=np.int64)
def transform(y):
 a=y.reshape((3,)*7)
 for i in range(7):a=np.moveaxis(np.tensordot(Ti,a,axes=(1,i)),0,i)
 return a
def blocks(y):
 a=transform(y);out=[[] for _ in range(8)]
 for m in range(8):
  for I in itertools.combinations(range(7),m):
   q=np.full((1<<m,7),2,dtype=int)
   for j,i in enumerate(I):q[:,i]=(np.arange(1<<m)>>j)&1
   out[m].append(a[tuple(q.T)])
 return [np.array(v,dtype=np.int64).T for v in out]
def operations(m,p,k):
 mod=p**k;n=1<<m;A=np.zeros((n,n),dtype=np.int64);ops=[]
 for j in range(n):
  A[j,j]=3*(m-j.bit_count()-2)
  for i in range(m):
   if not(j>>i&1):A[j|1<<i,j]=1
 A%=mod
 for i in range(n):
  M=A[i:,i:];v=0;mask=M%p!=0
  while not mask.any() and v<k-1:v+=1;mask=M%(p**(v+1))!=0
  if not mask.any():break
  j,l=np.argwhere(mask)[0]+i;A[[i,j]]=A[[j,i]];A[:,[i,l]]=A[:,[l,i]]
  d=p**v;u=pow(int(A[i,i]//d),-1,mod//d);q=(A[i+1:,i]//d*u)%(mod//d)
  A[i+1:,i+1:]=(A[i+1:,i+1:]-q[:,None]*A[i,i+1:])%mod
  ops.append((i,int(j),d,q))
 return ops
mods=[(2,5),(3,9),(5,2)]
ops={(m,p,k):operations(m,p,k) for m in range(8) for p,k in mods+[(3,1)]}
def modcheck(Y,p,k):
 mod=p**k
 for m,a in enumerate(Y):
  a=a.copy()%mod
  for i,j,d,q in ops[m,p,k]:
   a[[i,j]]=a[[j,i]]
   if np.any(a[i]%d):return False
   a[i+1:]=(a[i+1:]-q[:,None]*a[i])%mod
  if np.any(a[len(ops[m,p,k]):]):return False
 return True
def ratcheck(y):
 for u,v in itertools.combinations(range(7),2):
  I=[i for i in range(7) if i not in (u,v)]
  if np.any(contrasts(y,I).sum(axis=(u,v))):return False
 return True
def check(y):
 if not ratcheck(y):return False
 Y=blocks(y)
 return all(modcheck(Y,p,k) for p,k in mods)
def main():
 ix={tuple(w):i for i,w in enumerate(F)};rng=random.Random(20261229);bits=[sum(1<<j for j in [i]+N[i]) for i in range(2187)];full=(1<<2187)-1
 for seed in (1,2,3):
  A={ix[tuple(map(int,w))] for w in Path(f'/tmp/a373-fiber-seed-orbseed-{seed}.txt').read_text().split()};q=0
  for i in A:q^=bits[i]
  assert q.bit_count()==1485 and check(np.array([(q>>i)&1 for i in range(2187)]))
  print('seed',seed,'exact integer image passes',flush=True)
  # Explore parity-compatible patterns of the SAME hole count, generated
  # by adding two centers that may overlap. This is deliberately not a
  # representative sample of all possible hole patterns.
  choices=list(set(range(2187))-A);tested=rank3=rat=modfull=0
  for t in range(30000):
   a,b=rng.sample(choices,2);u=q^bits[a]^bits[b]
   if u.bit_count()!=1485:continue
   y=np.array([(u>>i)&1 for i in range(2187)],dtype=np.int64)
   H=1-y;assert all(sum(H[j] for j in N[i])%2==0 for i in range(2187))
   tested+=1
   if all(sum(H[j] for j in D2[i])%3==0 for i in range(2187)):
    rank3+=1
    if ratcheck(y):rat+=1
    if check(y):modfull+=1
   if tested>=100:break
  print('seed',seed,'parity-compatible equal-hole-count tests',tested,'shell2 mod3 pass',rank3,'rational pass',rat,'integer-image pass',modfull,flush=True)
if __name__=='__main__':main()
