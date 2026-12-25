"""Joint affine density-weighted second moment of 2-/3-variable corridors."""
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from math import comb
import numpy as np
F=730
a=np.fromfile('controlled-corridor-pair-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
b=np.fromfile('controlled-corridor-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
T={(2,1):a[:64].reshape(4,16,3),(2,2):a[64:].reshape(4,256,3),(3,1):b[:800].reshape(8,100,3),(3,2):b[800:].reshape(8,10000,3)}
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
P={}
for k in (2,3):
 d=k-1;rad=3**d+1;w=[free(6-d,sum(z//3**i%3!=0 for i in range(d)))if z!=rad-1 else (1,7,49)for z in range(rad)]
 for g in range(1<<k):
  v=(0,0,0)
  for i,t in enumerate(T[k,1][g]):v=plus(v,mult(tuple(map(int,t)),mult(w[i%rad],w[i//rad])))
  P[k,g]=v
@lru_cache(None)
def grouped(k,g,h):
 d=k-1;rad=3**d+1;table=T[k,h][g];idx=np.arange(len(table),dtype=np.int64);key=np.zeros(len(table),dtype=np.int64);delta=np.zeros(len(table),dtype=np.int64);mul=1
 mp=tuple(range(h-1));b=3**len(mp)+1
 lut=np.array([sum((z//3**x%3)*3**i for i,x in enumerate(mp))if z!=rad-1 else b-1 for z in range(rad)],dtype=np.int64)
 shift=np.array([sum(z//3**x%3!=0 for x in range(d)if x not in mp)if z!=rad-1 else 0 for z in range(rad)],dtype=np.int64)
 for _ in range(2*h):key+=mul*lut[idx%rad];delta+=shift[idx%rad];idx//=rad;mul*=b
 v=np.zeros((mul,3),dtype=np.int64);np.add.at(v[:,0],key,table[:,0]);np.add.at(v[:,1],key,table[:,1]+delta*table[:,0]);np.add.at(v[:,2],key,table[:,2]+2*delta*table[:,1]+delta*delta*table[:,0]);return v
@lru_cache(None)
def joint(k,l,h,g1,g2):
 if h==0:return mult(mult(P[k,g1],P[l,g2]),whole(2*(7-k-l)))
 A=grouped(k,g1,h);B=grouped(l,g2,h);acc=(0,0,0);size=3**(h-1)+1;unknown=6-(k+l-h-1)
 for i,(a,b)in enumerate(zip(A,B)):
  if not a[0]or not b[0]:continue
  f=r=0;q=i
  for _ in range(2*h):
   d=q%size;q//=size
   if d==size-1:r+=7
   else:
    f+=unknown
    while d:r+=d%3!=0;d//=3
  acc=plus(acc,mult(mult(tuple(map(int,a)),tuple(map(int,b))),free(f,r)))
 return mult(acc,whole(2*(7-k-l+h)))
S=[list(combinations(range(7),k))for k in (2,3)]
def solve(A,b):
 z=[list(map(Fraction,a))+[Fraction(v)]for a,v in zip(A,b)];m=len(b)
 for i in range(m):
  j=next(j for j in range(i,m)if z[j][i]);z[i],z[j]=z[j],z[i];q=z[i][i];z[i]=[x/q for x in z[i]]
  for j in range(m):
   if j!=i:
    q=z[j][i];z[j]=[x-q*y for x,y in zip(z[j],z[i])]
 return [a[-1]for a in z]
N=F**14
for goal in (1,7,31,127):
 gl=lambda s:sum((goal>>v&1)<<i for i,v in enumerate(s))
 E=[]
 for k,ss in zip((2,3),S):
  t=(0,0,0)
  for a in ss:t=plus(t,mult(P[k,gl(a)],whole(2*(7-k))))
  E.append(t)
 def cross(A,B):
  C=sorted(set(A)&set(B));a=C+[v for v in A if v not in C];b=C+[v for v in B if v not in C]
  return joint(len(A),len(B),len(C),gl(a),gl(b))
 aa=E[0];bb=E[1];ab=(0,0,0)
 for a,b in combinations(S[0],2):aa=plus(aa,scale(cross(a,b),2))
 for a,b in combinations(S[1],2):bb=plus(bb,scale(cross(a,b),2))
 for a in S[0]:
  for b in S[1]:ab=plus(ab,cross(a,b))
 mom=[[aa,ab],[ab,bb]]
 v=[E[0][0],E[1][0],E[0][1],E[1][1]]
 mat=[[mom[i%2][j%2][i//2+j//2]for j in range(4)]for i in range(4)]
 x=solve(mat,v);bound=sum(a*b for a,b in zip(v,x))/N
 print('goal',goal,'pair mean',float(Fraction(E[0][0],N)),'triple mean',float(Fraction(E[1][0],N)),'joint affine bound',float(bound),bound,flush=True)
