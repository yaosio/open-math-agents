"""No arbitrary cutoffs: rank-two paid blocks have bounded prime powers,
except removable perfect blocks. A useful block contains a stock prime.
The state graph is finite by SCCRankBound with K=2. The search allows
redundant backward credits: rejection excludes all SCC-rank-two banks.
Positive results are independently checked by exact arithmetic.
"""
from math import gcd
from functools import lru_cache
from sympy import factorint

def sigpow(p,e):return (p**(e+1)-1)//(p-1)
def rowcap(F):B=4*F*(F+1)+1;return 8*F*F*B**3
def expcap(p,L):
 e=0;x=p
 while x<=L:e+=1;x*=p
 return e
@lru_cache(maxsize=4096)
def fac(n):
 f=tuple((int(p),int(e)) for p,e in factorint(n).items())
 assert n==__import__('math').prod(p**e for p,e in f)
 return f

def candidates(Z,used,n):
 # Lazy singleton steps first; pair enumeration only if necessary.
 for p,v in sorted(fac(Z),reverse=True):
  if p in used:continue
  for a in ([v] if n%p==0 else range(1,v+1)):
   H=p**a;S=sigpow(p,a);W=Z*S//H
   if n%p==0 and W%p==0:continue
   yield ((p,a),),H,S,W
 L=rowcap(Z);seen=set()
 for p,_ in fac(Z):
  if p in used:continue
  for a in range(1,expcap(p,L)+1):
   P=p**a;SP=sigpow(p,a)
   for r,v in fac(Z*SP):
    if r==p or r in used:continue
    for b in range(1,min(v,expcap(r,L))+1):
     key=tuple(sorted(((p,a),(r,b))))
     if key in seen:continue
     seen.add(key)
     R=r**b;SR=sigpow(r,b);H=P*R;S=SP*SR
     if Z*S%H:continue
     if S==2*H and H%2==0:continue # removable even perfect block
     W=Z*S//H
     if any(n%s==0 and W%s==0 for s,_ in key):continue
     yield key,H,S,W

def search(n,stop_after=None):
 cap=4*(4*2**2+1)*n*n;seen=set();count=0
 def visit(Z,used):
  nonlocal count
  assert Z<=cap
  if gcd(Z,n)==1:return []
  key=(Z,used)
  if key in seen:return None
  seen.add(key);count+=1
  if stop_after is not None and count>stop_after:raise TimeoutError('exploratory stop, not a negative result')
  if any(n%p==0 and Z%p==0 for p in used):return None
  for data,H,S,W in candidates(Z,used,n):
   assert Z*S==W*H and W>Z
   tail=visit(W,used|frozenset(p for p,_ in data))
   if tail is not None:return [(data,H,S,W)]+tail
  return None
 try:path=visit(n,frozenset())
 except TimeoutError:return {'n':n,'status':'incomplete','states':count}
 if path is None:return {'n':n,'status':'no rank-two paid block path','states':count}
 R=S=1
 for _,h,s,z in path:R*=h;S*=s;assert n*S==R*z
 assert R//gcd(R,S)==n
 return {'n':n,'status':'witness','states':count,'m':R,'path':path}
if __name__=='__main__':
 for n in [90,96,108,210,432,1728]:print(search(n,stop_after=10000),flush=True)
