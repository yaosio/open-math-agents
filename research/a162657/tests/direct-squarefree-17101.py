"""Direct squarefree two-helper search after q=101 first for target 17^8*101.
The Lean direct two-coupon bound limits j; factorization completeness is
separately reported. Not a negative for arbitrary rank-three SCCs."""
import itertools, math, signal, json
from sympy import factorint,isprime
p,q,C,x=17,101,6,10
maxP=100*C**5*p**(3*x)
jmax=0
while p**(jmax+1)<=maxP:jmax+=1
print('bounded shift jmax',jmax,flush=True)
def val(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
def G(p,L):return (p**L-1)//(p-1)
class Stop(Exception):pass
def alarm(*a):raise Stop
signal.signal(signal.SIGALRM,alarm)
results=[];fail=[]
for j in range(jmax+1):
 L=x+j
 if G(p,L)%q==0:continue
 N=C*G(p,L)
 try:
  signal.alarm(4)
  f=factorint(N)
 except Stop:
  fail.append(j);print('factor incomplete',j,flush=True);continue
 finally:signal.alarm(0)
 if math.prod(int(r)**int(e) for r,e in f.items())!=N or not all(isprime(r) for r in f):fail.append(j);continue
 roots=[int(r) for r in f if r not in (p,q) and (r+1)%q]
 matches=[]
 for r,s in itertools.combinations(roots,2):
  if val(p,r+1)+val(p,s+1)==j:
   a=x+j-1;m=p**a*q*r*s;sig=G(p,L)*102*(r+1)*(s+1)
   assert m//math.gcd(m,sig)==p**8*q
   matches.append((r,s,m));print('FOUND',j,r,s,m,flush=True)
 results.append({'j':j,'N':N,'factors':{int(r):int(e) for r,e in f.items()},'matches':matches})
 print('j',j,'complete probable primality',len(f),'matches',len(matches),flush=True)
print('incomplete',fail,'matches',sum(len(r['matches']) for r in results),flush=True)
open('lts-2145-dec23/direct-squarefree-17101-factors.json','w').write(json.dumps(results))
