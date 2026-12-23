from math import gcd,prod,lcm
from sympy import primerange,n_order
from collections import defaultdict
def G(p,l):return (p**l-1)//(p-1)
def v(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
def generate(p,q,maxB=35000,Rmax=100000):
 U=defaultdict(list);N=defaultdict(list)
 for r in primerange(3,Rmax):
  if r in (p,q):continue
  c=v(q,r+1)
  if c>1:continue
  o=int(n_order(q,r)) if q%r!=1 else r
  for B in range(o,maxB+1,o):(U if c else N)[B].append(r)
 return U,N
def exact(p,q,b,B,choices):
 n=0;counts=[0]*len(choices)
 for a in range(1,41):
  for z,(S,R) in enumerate(choices):
   sr=prod(r+1 for r in R);y=b+v(q,G(2,S))+v(q,sr);assert y==B-1
   x=a+v(p,G(q,B))+v(p,sr)+v(p,G(2,S))
   if G(p,x+1)%q==0:continue
   m=p**x*q**y*2**(S-1)*prod(R)
   sig=G(p,x+1)*G(q,B)*G(2,S)*sr
   assert m//gcd(m,sig)==p**a*q**b
   counts[z]+=1;n+=1;break
  else:raise AssertionError
 return counts
p,q,T,K=3,5,4,3;U,N=generate(p,q,10000,40000);g=int(n_order(p,q))
done=set()
for B in range(10,10000):
 b=B-v(q,G(2,T))-K-1
 if b<1:continue
 A=U[B];Z=N[B]
 if len(A)>=K and 'optional' not in done:
  rr=next((r for r in Z if v(p,r+1)%g),None)
  if rr:
   R=A[:K];print('optional coupon',B,'r',rr,'root count',len(R),'witnesses',exact(p,q,b,B,[(T,R),(T,R+[rr])]))
   done.add('optional')
 if len(A)>=K+1 and 'swap' not in done:
  r=A[0];s=next((s for s in A if v(p,s+1)%g!=v(p,r+1)%g),None)
  if s:
   R=[z for z in A if z not in (r,s)][:K-1]
   print('swap coupon',B,'r,s',r,s,'credit',v(p,r+1),v(p,s+1),'witnesses',exact(p,q,b,B,[(T,R+[r]),(T,R+[s])]))
   done.add('swap')
 if len(done)==2:break
assert len(done)==2
p,q,T,U=5,7,3,12;g=int(n_order(p,q));K=max(T,U)-1
assert v(q,G(2,T))==v(q,G(2,U)) and v(p,G(2,T))%g!=v(p,G(2,U))%g
A,N=generate(p,q,35000,100000)
for B in range(20,35000):
 if len(A[B])>=K:
  b=B-v(q,G(2,T))-K-1
  if b<1:continue
  R=A[B][:K]
  print('menu',p,q,'lengths',T,U,'old common-return max',lcm(int(n_order(2,p)),int(n_order(2,q)))*p,'B',B,'witnesses',exact(p,q,b,B,[(T,R),(U,R)]))
  break
else:print('menu credits checked, no exact small stock found')
