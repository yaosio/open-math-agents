"""Exact six-Walsh-type moment enumeration for A49 under cap11 and m<=5."""
from math import comb
from collections import Counter
N=49;E=153;W=[1,-3,5,-7,9,-11];F=[(w*w-47)//2 for w in W]
def K(n,j,w):return sum((-1)**i*comb(w,i)*comb(n-w,j-i)for i in range(max(0,j-n+w),min(j,w)+1))
C=[]
for i in range(4):
 for j in range(4-i):
  C.append((comb(N,i)*comb(E,j),[K(N,i,(N-w)//2)*K(E,j,(E-z)//2) for w,z in zip(W,F)]))
qweights=[0,256,384,448,480,496,512,528,544,576,640,768]
for zero in [0,1]:
 ans=Counter();fvals={};example={}
 for Q in qweights:
  for f in range(Q+1):
   a=259+32*zero-3*Q//4+2*f
   if a<0 or a>1023-Q:continue
   for c in range(f%2,Q-f+1,2):
    b=Q-c-f;d=449-80*zero-3*Q//8+(c-3*f)//2;e=315+48*zero+Q//8-(c+f)//2
    n=[a,b,c,d,e,f]
    if min(n)<0:continue
    e2=E*E+sum(z*z*x for z,x in zip(F,n))
    if e2%1024 or not E<=e2//1024<=4*E:continue
    if any((v:=b+sum(x*y for x,y in zip(r,n)))<0 or v%1024 for b,r in C):continue
    if Q==256 and ((c-f)%32 or (c+7*f)%16):continue
    ans[Q]+=1;fvals.setdefault(Q,set()).add(f);example.setdefault(Q,n)
 print(zero,ans)
 for Q in ans:print(Q,'n11 range',min(fvals[Q]),max(fvals[Q]),'ex',example[Q])
