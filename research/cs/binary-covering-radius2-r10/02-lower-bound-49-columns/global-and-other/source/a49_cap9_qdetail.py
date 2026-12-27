from math import comb
from fractions import Fraction
from itertools import product
import time
N=49;E=comb(N,2)-1023; W=[1,-3,5,-7,9]
# Ehat=(W²−47)/2. The excess evaluation code has this signed spectrum.
F=[(w*w-47)//2 for w in W]
def K(n,k,w):return sum((-1)**j*comb(w,j)*comb(n-w,k-j) for j in range(max(0,k-(n-w)),min(k,w)+1))
# inverse 3x3 integer interpolation coefficients for last 3 types
def solve3(u,v,z):
 a,b,c=W[2:]
 out=[]
 for t,s,r in ((a,b,c),(b,a,c),(c,a,b)):
  num=z-(s+r)*v+s*r*u;den=(t-s)*(t-r)
  if num%den:return None
  out.append(num//den)
 return out
rows=[]
for i,j in sorted(product(range(N+1),range(E+1)),key=lambda p:sum(p)):
 if i+j>12:break
 C=[K(N,i,(N-w)//2)*K(E,j,(E-e)//2) for w,e in zip(W,F)]
 rows.append((i,j,comb(N,i)*comb(E,j),C))
t=time.time()
for zero in [0,1]:
 survivors=[];stat=[0,0,0]
 S=1024*zero-N;Q=1024*N-N*N
 for a in range(1024):
  for b in range(1024-a):
   z=solve3(1023-a-b,S-a*W[0]-b*W[1],Q-a*W[0]**2-b*W[1]**2)
   if z is None or min(z)<0:continue
   stat[0]+=1
   n=[a,b]+z
   e2=E*E+sum(c*w*w for c,w in zip(n,F))
   if e2%1024 or not E<=e2//1024<=10*E:continue
   stat[1]+=1
   ok=True
   for i,j,v,C in rows:
    val=v+sum(c*x for c,x in zip(n,C))
    if val<0 or val%1024:ok=False;break
   if ok and n[1]+n[2] in {0,256,384,448,480,496,512,528,544,576,640,768}:survivors.append(n)
 print("q384 survivors",[x for x in survivors if x[1]+x[2]==384]); print('zero',zero,'counts',stat,'survivors',len(survivors),'qweight',sorted(set(x[1]+x[2] for x in survivors)), 'q256n5mod16',sorted(set(x[2]%16 for x in survivors if x[1]+x[2]==256)), 'q384n5mod8',sorted(set(x[2]%8 for x in survivors if x[1]+x[2]==384)), 'examples',survivors[:5], 'sec',time.time()-t,flush=True)
