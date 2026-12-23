from sympy import factorint, primerange, n_order
from functools import lru_cache
from collections import deque
@lru_cache(None)
def fac(n):return tuple(factorint(n).items())
def sigma(r,e):return (r**(e+1)-1)//(r-1)
def v(n,p):
 e=0
 while n%p==0:n//=p;e+=1
 return e
# Overapprox allows repeated bases. If it closes, a negative certificate
# excludes all genuine q-neutral sequential walks (hence acyclic banks).
def closure(F,p,q,limit=1000):
 g=int(n_order(p,q));todo=deque([F]);seen={F};edges=[]
 while todo:
  Z=todo.popleft()
  for r,a in fac(Z):
   if r in (2,p,q):continue
   for e in range(1,a+1):
    s=sigma(r,e)
    if s%q==0:continue
    if v(s,p)%g:return None
    W=Z//(r**e)*s
    edges.append((Z,r,e,W))
    if W not in seen:
     if len(seen)>=limit:return None
     seen.add(W);todo.append(W)
 return seen,edges
if __name__=='__main__':
 found=[]
 for q in list(primerange(17,60)):
  for p in primerange(13,q):
   for B in range(2,9):
    F=sigma(q,B-1)
    if F%p==0 or F>10**13:continue
    c=closure(F,p,q,150)
    if c is None:continue
    seen,edges=c
    if 4<=len(seen)<=40 and any(e>1 for _,_,e,_ in edges):
     found.append((len(seen),p,q,B,F,seen,edges))
 for n,p,q,B,F,S,E in sorted(found,key=lambda x:(x[0],x[1],x[2],x[3]))[:12]:
  print('p,q,B,F,states',p,q,B,F,n,'S',sorted(S),'edges',E)
