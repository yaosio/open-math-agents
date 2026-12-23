from sympy import primerange,isprime,factorint,n_order
from math import gcd
def G(p,l):return (p**l-1)//(p-1)
def v(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
def closure(p,q,r):
 seen=set();todo=[r]
 while todo:
  s=todo.pop()
  if s in seen or s in (2,p,q) or (s+1)%q==0:continue
  seen.add(s)
  for t in factorint(s+1):todo.append(int(t))
 return seen
examples=[]
for q in primerange(17,250):
 for d in [3,5,7,11,13,17]:
  F=G(q,d)
  if not isprime(F) or len(str(F))>26:continue
  fac=factorint(F+1)
  if not any(e>=2 and s!=2 for s,e in fac.items()):continue
  for p in primerange(13,q):
   g=int(n_order(p,q))
   if v(p,F+1)%g:continue
   seen=closure(p,q,F)
   if any(v(p,s+1)%g for s in seen):continue
   for s,e in fac.items():
    s=int(s);e=int(e)
    if s in (2,p,q,F):continue
    for f in range(2,e+1):
     credit=v(p,G(s,f+1))
     if credit%g and G(s,f+1)%q:
      H=s**f;sr=(F+1)*G(s,f+1)
      assert ((F*sr)%(F*H))==0
      examples.append((p,q,d,F,s,f,credit,sorted(seen)))
      print('powered-only reachable',examples[-1],flush=True)
      break
    if examples and examples[-1][0:3]==(p,q,d):break
   if len(examples)>=3:break
  if len(examples)>=3:break
 if len(examples)>=3:break
print('found',len(examples))
