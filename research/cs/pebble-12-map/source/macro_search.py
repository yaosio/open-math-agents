# Exact test of short reduced affine group words for an expanding
# positive rational direction with compatible leading guards.
from math import isqrt,gcd
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 10
# affine homogeneous matrices (2x2 linear, translation numerator, denominator)
M={
 'A':(4,0,-1,1,-1,0,1),
 'B':(1,-1,0,4,0,1,1),
 'a':(1,0,1,4,1,1,4),
 'b':(4,1,0,1,-1,-1,4)
}
def mul(g,h):
 a,b,c,d,e,f,k=g;u,v,w,x,y,z,l=h
 return a*u+b*w,a*v+b*x,c*u+d*w,c*v+d*x,a*y+b*z+e*l,c*y+d*z+f*l,k*l
def direction(w,p,q):
 for z in w:
  if z=='A' and p>q:return False
  if z=='B' and p<q:return False
  a,b,c,d,_,_,_=M[z];p,q=a*p+b*q,c*p+d*q
  if min(p,q)<0 or p+q<=0:return False
  g=gcd(p,q);p//=g;q//=g
 return True
stats=[0]*(N+1);eig=[0]*(N+1);valid=[0]*(N+1);candidates=[]
def walk(w,h):
 if len(w):
  k=len(w);stats[k]+=1
  if w[0]!=w[-1].swapcase():
   a,b,c,d,e,f,den=h;t=a+d;dis=t*t-4*(a*d-b*c)
   if dis>=0:
    r=isqrt(dis)
    if r*r==dis:
     for l in set([(t+r)//2,(t-r)//2]):
      if l<den:continue
      p,q=b,l-a
      if p==q==0:p,q=l-d,c
      if p==q==0:continue # scalar case handled separately if needed
      if p<0 or (p==0 and q<0):p=-p;q=-q
      if p<0 or q<0:continue
      g=gcd(p,q);p//=g;q//=g
      eig[k]+=1
      if direction(w,p,q):
       valid[k]+=1;candidates.append((w,l,den,p,q,h))
 if len(w)==N:return
 for z,g in M.items():
  if w and w[-1]==z.swapcase():continue
  walk(w+z,mul(g,h))
walk('',(1,0,0,1,0,0,1))
for k in range(1,N+1):print(k,stats[k],eig[k],valid[k])
for w,l,den,p,q,h in candidates[:100]: print('candidate',w,'lambda',l,den,'dir',p,q,'map',h)
print(len(candidates),'candidates')
