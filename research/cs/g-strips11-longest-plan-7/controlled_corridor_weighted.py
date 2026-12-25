from fractions import Fraction
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import comb
import numpy as np,re,time
F=730
M=np.fromfile('controlled-corridor-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
T1=M[:800].reshape(8,100,3);T2=M[800:].reshape(8,10000,3)
def mult(a,b):
 x,y,z=a;v,w,q=b
 return x*v,y*v+x*w,z*v+2*y*w+x*q
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,k):return tuple(x*k for x in a)
def free(f,r):
 a=3**f;b=2*f*3**(f-1)if f else 0;c=b+4*f*(f-1)*3**(f-2)if f>=2 else b
 return a,b+r*a,c+2*r*b+r*r*a
H=(730,sum(comb(6,i)*2**i*i for i in range(7))+7,sum(comb(6,i)*2**i*i*i for i in range(7))+49)
@lru_cache(None)
def whole(k):return (1,0,0)if not k else mult(H,whole(k-1))
w=[free(4,(z%3!=0)+(z//3!=0))if z!=9 else (1,7,49)for z in range(10)]
P=[]
for g in range(8):
 v=(0,0,0)
 for i,t in enumerate(T1[g]):v=plus(v,mult(tuple(map(int,t)),mult(w[i%10],w[i//10])))
 P.append(v)
old=Path('controlled-corridor-tables.txt').read_text().splitlines()
assert all(P[g][0]==int(old[3*g])for g in range(8))
@lru_cache(None)
def grouped(g,h):
 table=T1[g]if h==1 else T2[g];idx=np.arange(len(table),dtype=np.int64);key=np.zeros(len(table),dtype=np.int64);delta=np.zeros(len(table),dtype=np.int64);mul=1
 mp=()if h==1 else (0,);b=3**len(mp)+1
 lut=np.array([sum((z//3**x%3)*3**i for i,x in enumerate(mp))if z!=9 else b-1 for z in range(10)],dtype=np.int64)
 shift=np.array([sum(z//3**x%3!=0 for x in range(2)if x not in mp)if z!=9 else 0 for z in range(10)],dtype=np.int64)
 for _ in range(2*h):key+=mul*lut[idx%10];delta+=shift[idx%10];idx//=10;mul*=b
 v=np.zeros((mul,3),dtype=np.int64);np.add.at(v[:,0],key,table[:,0]);np.add.at(v[:,1],key,table[:,1]+delta*table[:,0]);np.add.at(v[:,2],key,table[:,2]+2*delta*table[:,1]+delta*delta*table[:,0]);return v
@lru_cache(None)
def joint(h,g1,g2):
 if h==0:return mult(mult(P[g1],P[g2]),whole(2))
 A=grouped(g1,h);B=grouped(g2,h);acc=(0,0,0);size=2 if h==1 else 4;unknown=2 if h==1 else 3
 for i,(a,b)in enumerate(zip(A,B)):
  if not a[0]or not b[0]:continue
  f=r=0;q=i
  for _ in range(2*h):
   d=q%size;q//=size
   if d==size-1:r+=7
   else:f+=unknown;r+=d!=0
  acc=plus(acc,mult(mult(tuple(map(int,a)),tuple(map(int,b))),free(f,r)))
 return mult(acc,whole(2*(1+h)))
S=list(combinations(range(7),3));N=F**14
for goal in (1,7,31,127):
 def gl(s):return sum((goal>>v&1)<<i for i,v in enumerate(s))
 E=(0,0,0)
 for s in S:E=plus(E,mult(P[gl(s)],whole(8)))
 E2=E
 for a,b in combinations(S,2):
  C=sorted(set(a)&set(b));aa=C+[v for v in a if v not in C];bb=C+[v for v in b if v not in C]
  ga,gb=sorted((gl(aa),gl(bb)));E2=plus(E2,scale(joint(len(C),ga,gb),2))
 a,b,c=E2;u,v=E[:2];det=a*c-b*b
 bound=Fraction(c*u*u-2*b*u*v+a*v*v,det*N)
 print('goal',goal,'unweighted',float(Fraction(u*u,a*N)),'affine weighted',float(bound),bound,flush=True)
