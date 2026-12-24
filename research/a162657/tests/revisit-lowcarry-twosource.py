"""Bounded two-source valuation-bank search on residual targets.
For each target shift (x,y), compute exact missing target credits.
An odd bank is financed by F=G_p(x+1)G_q(y+1), plus the binary
numerator, and contributes exactly those credits. Use small root
closure, then limited charged-root combinations, not enormous m."""
import csv,collections,math,itertools
from functools import lru_cache
from sympy import primerange,factorint
P=list(map(int,primerange(3,10001)))
def v(n,p):
 t=0
 while n%p==0:n//=p;t+=1
 return t
@lru_cache(None)
def roots(s,L):
 return frozenset(r for r in P if r!=s and (L%r==0 if s%r==1 else pow(s,L%(r-1),r)==1))
@lru_cache(None)
def fac(n):return tuple(int(r) for r in factorint(n))
@lru_cache(None)
def g(s,L):return (s**L-1)//(s-1)
@lru_cache(None)
def credit(s,L,p):return v(g(s,L),p)
def closure(p,q,R):
 C=set();todo=list(R)
 for r in todo:
  if r in C or r in (2,p,q) or (r+1)%p==0 or (r+1)%q==0:continue
  C.add(r);todo.extend(fac(r+1))
 return C
def try_pair(p,q,a,b):
 # All candidates are exact fixed-point target rows for any bank.
 # Check smallest total corrections first.
 for z in range(1,11):
  for u in range(max(0,z-5),min(5,z)+1):
   w=z-u;x=a+u;y=b+w
   J=u-credit(q,y+1,p);K=w-credit(p,x+1,q)
   if min(J,K)<0:continue
   F=g(p,x+1)*g(q,y+1)
   S=(roots(p,x+1)|roots(q,y+1))-{p,q,2}
   R=closure(p,q,S)
   budget=v(F,2)+sum(v(r+1,2) for r in R)
   # Include a bounded extension of binary stock anticipation; final
   # exact ledger pays it from the chosen descendants if necessary.
   for L in range(1,budget+16):
    JP=J-credit(2,L,p);KQ=K-credit(2,L,q)
    if min(JP,KQ)<0:continue
    B=roots(2,L)
    N=closure(p,q,R|B)
    Z=v(F,2)+sum(v(r+1,2) for r in N)
    # Charged candidates funded either directly or through neutral descendants.
    C=(S|B|{r for s in N for r in fac(s+1)})-N-{p,q,2}
    C=[r for r in C if v(r+1,p)<=JP and v(r+1,q)<=KQ and ((r+1)%p==0 or (r+1)%q==0)]
    # Match charge vector using at most 2 charged helpers.
    if JP==KQ==0:menus=[()]
    else:menus=(t for k in (1,2) for t in itertools.combinations(C,k) if sum(v(r+1,p) for r in t)==JP and sum(v(r+1,q) for r in t)==KQ)
    for T in menus:
     V=N|set(T)
     if L-1>Z+sum(v(t+1,2) for t in T):continue
     W=F*g(2,L)*math.prod(t+1 for t in V)
     H=math.prod(V)
     if W%H:continue
     return x,y,L,tuple(sorted(V))
 return None
out=[];remaining=[]
for r in csv.DictReader(open('revisit-lowcarry-exact-residual.csv')):
 p,q,a,b=map(int,[r[x] for x in ('p','q','a','b')])
 # The pending small-prime PR covers p<=11; prioritize actual gap.
 if p<13:continue
 Z=try_pair(p,q,a,b)
 if Z:out.append((p,q,a,b,*Z[:3],';'.join(map(str,Z[3]))))
 else:remaining.append((p,q,a,b))
 if (len(out)+len(remaining))%100==0:print('checked',len(out)+len(remaining),'successes',len(out),flush=True)
with open('revisit-lowcarry-twosource.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','x','y','binary_length','bank']);w.writerows(out)
with open('revisit-lowcarry-twosource-residual.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b']);w.writerows(remaining)
print('two-source successes',len(out),'remaining',len(remaining),'pairs',len({(p,q) for p,q,_,_ in remaining}))
