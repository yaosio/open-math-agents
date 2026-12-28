#!/usr/bin/env python3
"""Exact MacWilliams check of auxiliary 8-divisible binary code C+2T."""
from math import comb
from collections import Counter
def K(j,i,n):return sum((-1)**h*comb(i,h)*comb(n-i,j-h) for h in range(max(0,j-n+i),min(j,i)+1))
def check(Q,T,a,W):
 C=Q//4+44-2*len(T);L=C+2*len(T);d=11
 assert sum(a)==C
 m=max(max(W),max(T)).bit_length();N=1<<m
 sg=lambda x,y:(-1)**((x&y).bit_count()%2)
 # N from quotient dimension (not count): m=5 or6 by W max
 A=Counter();n=Counter()
 for h in range(N):
  f=20+2*sum(sg(h,t) for t in T)+sum((c-(2048//N)//4)*sg(h,w) for c,w in zip(a,W))
  assert f%16==0
  nh=f//16-3*(h==0);assert 0<=nh<=2
  n[nh]+=1
  w=sum(c for c,x in zip(a,W) if sg(h,x)<0)+2*sum(sg(h,x)<0 for x in T)
  A[w]+=1
 c2=3*Q//4+12*len(T)+402;c0=c2-509;c1=2048-c0-c2
 for i,cn in enumerate((c0,c1,c2)):
  assert cn>=n[i]
  A[Q//8+32-8*i]+=cn-n[i]
 assert sum(A.values())==2048 and A[0]==1 and all(x%8==0 for x in A)
 B=[]
 for j in range(L+1):
  z=sum(c*K(j,w,L) for w,c in A.items())
  if z%2048 or z<0:return False,A,('fail',j,z)
  B.append(z//2048)
 return B[1]==0 and B[2]==len(T),A,('B1..5',B[1:6])
if __name__=='__main__':
 from q384_parseval import cases,values,Q
 for T,x,P in cases[1:]:
  a=next(iter(values(T,x,0,True)));print('384',T,x,check(384,list(T)+([16+x]if x!=-1 else []),a,[16+y for y in Q]))
 from q448_spectra import cases,spectra,W
 for i,(T,off) in enumerate(cases):
  for a in sorted(spectra(T,True)):
   print('448',i,a,check(448,[x|(y<<3)for x,y in T],a,[x|(y<<3) for x,y in W]))
