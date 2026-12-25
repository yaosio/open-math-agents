from fractions import Fraction
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import comb
import numpy as np
F=730;n=7;N=F**14;D=4
M=np.fromfile('controlled-corridor-moments4.bin',dtype=np.uint64).reshape(-1,D+1)
T1=M[:800].reshape(8,100,D+1);T2=M[800:].reshape(8,10000,D+1)
def mult(a,b):return tuple(sum(comb(j,i)*a[i]*b[j-i]for i in range(j+1))for j in range(D+1))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,k):return tuple(x*k for x in a)
@lru_cache(None)
def free(f,r):return tuple(sum(comb(f,i)*2**i*(r+i)**j for i in range(f+1))for j in range(D+1))
H=plus(free(6,0),tuple(7**i for i in range(D+1)))
@lru_cache(None)
def whole(k):return (1,0,0,0,0)if not k else mult(H,whole(k-1))
w=[free(4,(z%3!=0)+(z//3!=0))if z!=9 else tuple(7**j for j in range(D+1))for z in range(10)]
P=[]
for g in range(8):
 v=(0,)*5
 for i,t in enumerate(T1[g]):v=plus(v,mult(tuple(map(int,t)),mult(w[i%10],w[i//10])))
 P.append(v)
old=Path('controlled-corridor-tables.txt').read_text().splitlines();assert all(P[g][0]==int(old[3*g])for g in range(8))
@lru_cache(None)
def grouped(g,h):
 table=T1[g]if h==1 else T2[g];mp=()if h==1 else (0,);b=3**len(mp)+1
 lut=[sum((z//3**x%3)*3**i for i,x in enumerate(mp))if z!=9 else b-1 for z in range(10)]
 shift=[sum(z//3**x%3!=0 for x in range(2)if x not in mp)if z!=9 else 0 for z in range(10)]
 out=[(0,)*5 for i in range(b**(2*h))]
 for idx,t in enumerate(table):
  if not t[0]:continue
  key=delta=0;mul=1
  for _ in range(2*h):z=idx%10;idx//=10;key+=mul*lut[z];mul*=b;delta+=shift[z]
  out[key]=plus(out[key],mult(tuple(map(int,t)),tuple(delta**j for j in range(D+1))))
 return out
@lru_cache(None)
def joint(h,g1,g2):
 if h==0:return mult(mult(P[g1],P[g2]),whole(2))
 A=grouped(g1,h);B=grouped(g2,h);acc=(0,)*5;size=2 if h==1 else 4;unknown=2 if h==1 else 3
 for i,(a,b)in enumerate(zip(A,B)):
  if not a[0]or not b[0]:continue
  f=r=0;q=i
  for _ in range(2*h):
   d=q%size;q//=size
   if d==size-1:r+=7
   else:f+=unknown;r+=d!=0
  acc=plus(acc,mult(mult(a,b),free(f,r)))
 return mult(acc,whole(2*(1+h)))
def solve(A,b):
 z=[list(map(Fraction,a))+[Fraction(v)]for a,v in zip(A,b)];m=len(b)
 for i in range(m):
  j=next(j for j in range(i,m)if z[j][i]);z[i],z[j]=z[j],z[i];q=z[i][i];z[i]=[x/q for x in z[i]]
  for j in range(m):
   if j!=i:
    q=z[j][i];z[j]=[x-q*y for x,y in zip(z[j],z[i])]
 return [a[-1]for a in z]
S=list(combinations(range(7),3))
for goal in (1,7,31,127):
 gl=lambda s:sum((goal>>v&1)<<i for i,v in enumerate(s))
 E=(0,)*5
 for s in S:E=plus(E,mult(P[gl(s)],whole(8)))
 E2=E
 for a,b in combinations(S,2):
  C=sorted(set(a)&set(b));aa=C+[v for v in a if v not in C];bb=C+[v for v in b if v not in C];ga,gb=sorted((gl(aa),gl(bb)));E2=plus(E2,scale(joint(len(C),ga,gb),2))
 v=E[:3];mat=[[E2[i+j]for j in range(3)]for i in range(3)];x=solve(mat,v);bound=sum(a*b for a,b in zip(v,x))/N
 a,b,c=E2[:3];u,w1=E[:2];aff=Fraction(c*u*u-2*b*u*w1+a*w1*w1,(a*c-b*b)*N)
 print('goal',goal,'affine',float(aff),'quadratic',float(bound),bound,flush=True)
