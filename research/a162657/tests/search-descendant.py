from math import gcd,prod
from sympy import primerange,isprime,factorint,n_order
def G(p,l):return (p**l-1)//(p-1)
def v(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
def descend_chain(p,q,r,limit=4):
 # disjoint odd primes, all q-neutral. Explore a chain from its last numerator.
 todo=[([r],r)]
 while todo:
  chain,last=todo.pop(0)
  if len(chain)>1 and v(p,prod(r+1 for r in chain))%int(n_order(p,q)):return chain
  if len(chain)>=limit:continue
  for s in factorint(last+1,limit=20000):
   s=int(s)
   if s in [2,p,q,*chain] or not isprime(s) or (s+1)%q==0:continue
   todo.append((chain+[s],s))
examples={};count=0
for q in primerange(17,180):
 for d in [3,5,7,11]:
  F=G(q,d)
  if not isprime(F):continue
  r=F
  if len(str(r))>20:continue
  for p in primerange(13,q):
   if (r+1)%p==0:continue
   chain=descend_chain(p,q,r)
   if chain is None:continue
   n=len(chain)
   if n in examples:continue
   examples[n]=(p,q,d,chain)
   print('prime-stock descendant',p,q,d,'chain',chain,flush=True)
   g=int(n_order(p,q));R=prod(chain);sr=prod(r+1 for r in chain)
   assert (F*sr)%R==0 and sr%q!=0 and v(p,sr)%g
   counts=[0,0]
   for k in range(1,4):
    b=d*k-1
    u=v(p,G(q,b+1))
    hard=[j*g-u-1 for j in range(1,4) if j*g-u-1>0]
    for a in sorted(set(range(1,21))|set(hard)):
     for idx,H in enumerate([1,R]):
      S=1 if H==1 else sr
      A=a+v(p,G(q,b+1))+v(p,S)
      if G(p,A+1)%q==0:continue
      m=p**A*q**b*H;sig=G(p,A+1)*G(q,b+1)*S
      assert m//gcd(m,sig)==p**a*q**b
      counts[idx]+=1;count+=1;break
     else:raise AssertionError
   assert counts[1]>0
   print('exact witnesses by alternative',counts,flush=True)
  if len(examples)>=3:break
 if len(examples)>=3:break
print('distinct chain lengths',sorted(examples),'exact checks',count)
assert examples
