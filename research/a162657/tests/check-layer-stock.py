from math import gcd,lcm,prod
from sympy import factorint, mobius, primerange,n_order, cyclotomic_poly, symbols
def G(p,l):return (p**l-1)//(p-1)
def v(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
# independent residue check and low roots on manageable squarefree layers
X=symbols('x');nres=nroots=0
for p in primerange(3,50):
 for d in range(3,160,2):
  if any(e>1 for e in factorint(d).values()):continue
  mod=p*p;z=1
  for j in range(1,d+1):
   if d%j:continue
   z=z*pow((pow(p,j,mod)-1)%mod,int(mobius(d//j)),mod)%mod
  assert z==(1-int(mobius(d))*p)%mod and z*z%mod!=1;nres+=1
 root_map={}
 for d in [3,5,7,11,15,21]:
  C=int(cyclotomic_poly(d,X).subs(X,p))
  candidates=[int(r) for r in factorint(C) if v(p,int(r)+1)<=1]
  assert candidates
  r=candidates[0];root_map.setdefault(r,[]).append(d)
  assert G(p,d)%r==0
  nroots+=1
 assert max(map(len,root_map.values()))<=2
print('squarefree residues',nres,'factored layers',nroots)
# test q-marker neutrality with large or small nonprimitive roots
for p,q in [(3,5),(3,7),(5,7),(7,11),(13,17)]:
 for d in [q,3*q,5*q]:
  if any(e>1 for e in factorint(d).values()):continue
  C=int(cyclotomic_poly(d,X).subs(X,p))
  if len(str(C))>31:continue
  for r in factorint(C):
   if r not in (p,q):assert (r+1)%q
# actual adaptive larger-source bank choices for p=3,q=5
from collections import defaultdict
p,q,T=3,5,4;K=T*p-1; k=v(q,G(2,T))
maxB=35000
units=defaultdict(list);neutral=defaultdict(list)
for r in primerange(3,50000):
 if r in (p,q):continue
 c=v(q,r+1)
 if c>1:continue
 order=int(n_order(q,r)) if q%r!=1 else r
 for B in range(order,maxB+1,order):
  (units if c else neutral)[B].append(r)
candidates=[]
for B in range(k+K+2,maxB+1):
 U=units[B];N=neutral[B]
 if len(U)>=K and not any(i==0 for _,_,i in candidates):
  candidates.append((B,U[:K],0))
 if len(U)>=K-1 and len(N)>=T*q*p-1-(K-1) and not any(i==1 for _,_,i in candidates):
  candidates.append((B,U[:K-1]+N[:T*q*p-1-(K-1)],1))
 if len(candidates)==2:break
for B,R,i in candidates:
 S=T*q**i; b=B-k-K-1
 assert b>0 and G(q,B)%prod(R)==0
 sigR=prod(r+1 for r in R)
 assert v(q,sigR)+v(q,G(2,S))==k+K and v(2,sigR)>=S*p-1
 counts=[0,0]
 for a in range(1,21):
  for idx,t in enumerate([S,S*p]):
   y=B-1;x=a+v(p,G(q,B))+v(p,sigR)+v(p,G(2,t))
   if G(p,x+1)%q==0:continue
   m=p**x*q**y*2**(t-1)*prod(R)
   sig=G(p,x+1)*G(q,y+1)*G(2,t)*sigR
   assert m//gcd(m,sig)==p**a*q**b
   counts[idx]+=1;break
  else:raise AssertionError
 print('adaptive larger-source',B,'lift',i,'roots',len(R),'exact witnesses',counts)
assert candidates
