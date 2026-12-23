"""Complete nonperfect rank-two candidate generator with per-row stock
exponent bounds (CofundedCompanionCharge, RankTwoExponentBudget). It
omits two-row blocks if one is independently payable, because those can
be split into two singleton payments. Perfect even block omission is
sound for existence. An explicit time cap is exploratory only.
"""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from functools import lru_cache
from math import gcd
import signal,sys,json
s=SourceFileLoader('rank',str(Path(__file__).with_name('rank-two-block-search.py')) if Path(__file__).with_name('rank-two-block-search.py').exists() else 'lts-2015-dec23/rank-two-block-search.py').load_module()
@lru_cache(maxsize=200000)
def fac(n):return s.fac(n)
def G(p,e):return s.sigpow(p,e)
def maxexp(p,A,C):return A+s.expcap(p,4*C**3*p**(A+1))
def cyc_candidates(Z,used,n):
 stock=dict(fac(Z));anchors=[p for p in stock if p not in used];seen=set()
 def test(p,a,r,b,GP,GR):
  key=tuple(sorted(((p,a),(r,b))))
  if key in seen:return
  seen.add(key);H=p**a*r**b;S=GP*GR
  if Z*S%H or S==2*H and H%2==0:return
  W=Z*S//H
  if any(n%x==0 and W%x==0 for x,_ in key):return
  yield key,H,S,W
 # Both primes stocked: no factoring of potentially enormous geometric rows.
 for i,p in enumerate(anchors):
  A=stock[p]
  for r in anchors[i+1:]:
   B=stock[r];Pa=maxexp(p,A,r**B);Rb=maxexp(r,B,p**A)
   for a in range(A+1,Pa+1):
    GP=G(p,a)
    for b in range(B+1,Rb+1):
     if GP%r**(b-B):continue
     GR=G(r,b)
     if GR%p**(a-A):continue
     yield from test(p,a,r,b,GP,GR)
 # Only p stocked: companion's effective contribution C=1, giving tiny
 # additive cap on anchor exponent. Other row must divide G_p(a+1).
 for p in anchors:
  A=stock[p]
  for a in range(A+1,maxexp(p,A,1)+1):
   GP=G(p,a)
   for r,B in fac(GP):
    if r==p or r in stock or r in used:continue
    for b in range(1,B+1):
     GR=G(r,b)
     if GR%p**(a-A):continue
     yield from test(p,a,r,b,GP,GR)
def single(Z,used,n):
 for p,e in sorted(fac(Z),reverse=True):
  if p in used:continue
  for a in ([e] if n%p==0 else range(1,e+1)):
   H=p**a;S=G(p,a);W=Z*S//H
   if n%p==0 and W%p==0:continue
   yield ((p,a),),H,S,W

def search(n,seconds=30,order='cycles',prefix=None):
 cap=68*n*n;seen=set();count=0
 def visit(Z,used):
  nonlocal count
  assert Z<=cap
  if gcd(n,Z)==1:return []
  key=(Z,used)
  if key in seen:return None
  seen.add(key);count+=1
  if any(n%p==0 and Z%p==0 for p in used):return None
  options=(cyc_candidates,single) if order=='cycles' else (single,cyc_candidates)
  for fn in options:
   for data,H,S,W in fn(Z,used,n):
    assert Z*S==W*H and W>Z
    tail=visit(W,used|frozenset(p for p,_ in data))
    if tail is not None:return [(data,H,S,W)]+tail
  return None
 def timeout(a,b):raise TimeoutError
 signal.signal(signal.SIGALRM,timeout);signal.alarm(seconds)
 if prefix is None:prefix=[]
 Z=n if not prefix else prefix[-1][3];U=frozenset(p for data,_,_,_ in prefix for p,_ in data)
 try:path=visit(Z,U)
 except TimeoutError:return {'n':n,'status':'INCOMPLETE timeout','states':count}
 finally:signal.alarm(0)
 if path is None:return {'n':n,'status':'no rank-two paid block path','states':count,'prefix':prefix}
 path=prefix+path;R=S=1
 for _,h,s,z in path:R*=h;S*=s;assert n*S==R*z
 assert R//gcd(R,S)==n
 return {'n':n,'status':'witness','states':count,'m':R,'path':path}
if __name__=='__main__':
 for n in [210,90,96,108,17**8*101]:print(search(n,seconds=90),flush=True)
