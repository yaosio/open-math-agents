"""Necessary spectra of three/five/seven/nine/eleven zero-W chars."""
from math import comb
def sols(c):
 W=[b for b in range(1,c+1)if c-2*b<=3 and c-2*b!=1]
 R=[]
 def rec(i,r,s,t,v):
  if i==len(W):
   if r==s==t==0:
    K=lambda j,b:sum((-1)**h*comb(b,h)*comb(c-b,j-h)for h in range(max(0,j-c+b),min(j,b)+1))
    B=[comb(c,j)+sum(x*K(j,b)for x,b in zip(v,W))for j in range(c+1)]
    if all(w>=0 and w%32==0 for w in B):R.append(v)
   return
  b=W[i]
  for x in range(min(r,s//b,t//(b*(b-1))if b>1 else 31)+1):
   rec(i+1,r-x,s-b*x,t-b*(b-1)*x,v+[x])
 rec(0,31,c*16,c*(c-1)*8,[])
 return W,R
for c in [5,7,9,11]:
 W,R=sols(c);print(c,W,len(R),R)
 assert all(all(x==0 for b,x in zip(W,v)if b%2)for v in R)
