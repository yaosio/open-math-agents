"""Exact first two guard-density moments; optimize Cauchy with affine weight.
Works with signed weights: X=0 implies weighted X=0, and Cauchy applies."""
from fractions import Fraction
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import comb
import numpy as np,re,time
F=730;n=7
M=np.fromfile('strong-four-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
T={1:M[:784],2:M[784:]}
log=Path('strong-four-slice-moments.log').read_text()
single=tuple(map(int,re.search(r'single moments (\d+) (\d+) (\d+)',log).groups()))
same=tuple(map(int,re.search(r'different outsider moments (\d+) (\d+) (\d+)',log).groups()))
def mult(a,b):
 x,y,z=a;v,w,q=b
 return x*v,y*v+x*w,z*v+2*y*w+x*q
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,k):return tuple(x*k for x in a)
H=(730,sum(comb(6,i)*2**i*i for i in range(7))+7,sum(comb(6,i)*2**i*i*i for i in range(7))+49)
@lru_cache(None)
def whole(k):
 return (1,0,0)if not k else mult(H,whole(k-1))
def free(f,r):
 a=3**f;b=2*f*3**(f-1)if f else 0;c=b+4*f*(f-1)*3**(f-2)if f>=2 else b
 return a,b+r*a,c+2*r*b+r*r*a
@lru_cache(None)
def grouped(maps):
 h=len(maps);rad=28;table=T[h];idx=np.arange(len(table),dtype=np.int64);key=np.zeros(len(table),dtype=np.int64);delta=np.zeros(len(table),dtype=np.int64);mul=1
 for mp in maps:
  b=3**len(mp)+1;lut=np.array([sum((z//3**x%3)*3**i for i,x in enumerate(mp))if z!=27 else b-1 for z in range(rad)],dtype=np.int64)
  shift=np.array([sum(z//3**x%3!=0 for x in range(3)if x not in mp)if z!=27 else 0 for z in range(rad)],dtype=np.int64)
  for _ in range(2):
   key+=mul*lut[idx%rad];delta+=shift[idx%rad];idx//=rad;mul*=b
 v=np.zeros((mul,3),dtype=np.int64)
 np.add.at(v[:,0],key,table[:,0]);np.add.at(v[:,1],key,table[:,1]+delta*table[:,0]);np.add.at(v[:,2],key,table[:,2]+2*delta*table[:,1]+delta*delta*table[:,0]);return v
def local_vs(E,C,v):
 triple,pivot=E;order=list(C)+[z for z in triple if z not in C];return [z for z in order if z!=v]+[pivot]
@lru_cache(None)
def mixed(m1,m2,unions):
 A=grouped(m1);B=grouped(m2);assert len(A)==len(B);h=len(m1);acc=(0,0,0);sizes=[3**len(m)+1 for m in m1]
 for i,(a,b)in enumerate(zip(A,B)):
  if not a[0]or not b[0]:continue
  f=r=0;q=i
  for size,u in zip(sizes,unions):
   for _ in range(2):
    d=q%size;q//=size
    if d==size-1:r+=7
    else:
     f+=6-u
     while d:r+=d%3!=0;d//=3
  acc=plus(acc,mult(mult(tuple(map(int,a)),tuple(map(int,b))),free(f,r)))
 return mult(acc,whole(2*(1+h)))
def joint(A,B):
 a,pa=A;b,pb=B;C=sorted(set(a)&set(b));h=len(C)
 if h==0:return mult(mult(single,single),whole(2))
 if h==3:return mult(same,whole(8))
 m1=[];m2=[];unions=[]
 for v in C:
  x=local_vs(A,C,v);y=local_vs(B,C,v);c=sorted(set(x)&set(y));m1.append(tuple(x.index(q)for q in c));m2.append(tuple(y.index(q)for q in c));unions.append(len(set(x)|set(y)))
 return mixed(tuple(m1),tuple(m2),tuple(unions))
B=[(x,y)for x in combinations(range(n),3)for y in range(n)if y not in x]
t=time.monotonic();E=scale(mult(single,whole(8)),len(B));E2=E
for A,C in combinations(B,2):E2=plus(E2,scale(joint(A,C),2))
N=F**14
print('raw density moments E',E,'E2',E2,flush=True)
print('unweighted',float(Fraction(E[0]**2,E2[0]*N)),flush=True)
assert abs(float(Fraction(E[0]**2,E2[0]*N))-0.8250476144635775)<1e-12
# Optimal affine weight w(K)=a+bK solves 2x2 normal equations exactly.
a,b,c=E2;u,v=E[:2];det=a*c-b*b
bound=Fraction(c*u*u-2*b*u*v+a*v*v,det*N)
print('affine density weighted lower',float(bound),bound,'seconds',time.monotonic()-t)
