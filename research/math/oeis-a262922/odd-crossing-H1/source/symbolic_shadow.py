"""Exact constant-q shadow paths using independent prime-power residue sets.

For fixed R,q, a,w with 0<a<=6q, gcd(a,q)=1, 0<=w<=48q,
C=(a*i+(R-1)*a-w)/q. On each step g divides gcd(a,w) if q
does not change. Every choice induces exact prime-power restrictions
on the unknown starting counter i0. CRT makes these independent.
Zero b=(R-1)a-w is impossible once i>6q², since gcd(C,i)=i/q.
"""
from functools import lru_cache
from math import gcd
import sys; sys.setrecursionlimit(100000)
import time,sys
@lru_cache(None)
def factor(n):
 n=abs(n);ret=[];p=2
 while p*p<=n:
  if n%p==0:
   m=1
   while n%p==0:n//=p;m*=p
   ret.append((p,m))
  p+=1
 if n>1:ret.append((n,n))
 return tuple(ret)
@lru_cache(None)
def divisors(n):
 ds=[1]
 for p,m in factor(n):
  powers=[];r=p
  while r<=m:powers.append(r);r*=p
  ds+=[x*r for x in ds[:] for r in powers]
 return tuple(sorted(ds))
@lru_cache(None)
def repeat_pattern(new,old):
 assert new%old==0
 return ((1<<new)-1)//((1<<old)-1)
@lru_cache(None)
def residue_mask(new,m,r):
 return repeat_pattern(new,m)<<r
def constrain(dom,p,m,r,equal):
 r%=m;old,mask=dom.get(p,(1,1));new=max(old,m)
 if new>old:mask*=repeat_pattern(new,old)
 f=residue_mask(new,m,r)
 mask=mask&f if equal else mask&~f
 if not mask:return False
 dom[p]=(new,mask);return True
def test(R,q,cap=100,maxnodes=2000000,reuse=False,tight=False):
 fq=dict(factor(q));nodes=0;longest=0;survivors=0;proven={}; rootmax=0
 wmax=(30 if tight else 48)*q;amax=6*q
 def visit(a,w,j,dom):
  nonlocal nodes,longest,survivors,rootmax
  nodes+=1;longest=max(longest,j);rootmax=max(rootmax,j)
  if reuse and (a,w) in proven:
   rootmax=max(rootmax,j+proven[a,w]);longest=max(longest,rootmax);return True
  if j>=cap or nodes>maxnodes:
   survivors+=1;return False
  b=(R-1)*a-w
  if not b:return True
  fb=dict(factor(b));d=dom.copy()
  # Actual denominator q cannot grow, so no p|q divides gcd(C,i).
  for p,m in fq.items():
   if b%p==0:
    P=m*p;r=(-b*pow(a,-1,P)-j)%P
    if not constrain(d,p,P,r,False):return True
  for g in divisors(gcd(a,w)):
   if g==1:
    aa=a+q;ww=w+a
    if aa>amax or ww>wmax:continue
   else:aa=a//g;ww=(w+a)//g
   if tight and ww>6*aa+6*q:continue
   d1=d.copy();ok=True
   fg=dict(factor(g))
   for p,m in fb.items():
    if p in fq:continue
    P=fg.get(p,1)
    if P>1 and not constrain(d1,p,P,-j,True):ok=False;break
    if P<m and not constrain(d1,p,P*p,-j,False):ok=False;break
   if ok and not visit(aa,ww,j+1,d1):return False
  return True
 for a in range(1,amax+1):
  if gcd(a,q)!=1:continue
  for w in range(min(wmax,6*a+6*q)+1 if tight else wmax+1):
   b=(R-1)*a-w;d={};rootmax=0
   for p,m in fq.items():assert constrain(d,p,m,-b*pow(a,-1,m),True)
   if not visit(a,w,0,d):return nodes,longest,survivors
   if reuse:proven[a,w]=rootmax
 return nodes,longest,survivors
if __name__=='__main__':
 q=int(sys.argv[1]);lo=int(sys.argv[2]) if len(sys.argv)>2 else 4;hi=int(sys.argv[3]) if len(sys.argv)>3 else 125;cap=int(sys.argv[4]) if len(sys.argv)>4 else 100
 t=time.monotonic();nodes=0;maxlen=0;unc=0
 for R in range(lo,hi+1):
  n,l,s=test(R,q,cap,reuse=("reuse" in sys.argv[5:]),tight=("tight" in sys.argv[5:]));nodes+=n;maxlen=max(maxlen,l);unc+=bool(s)
  print('Q',q,'R',R,'nodes',n,'maxlen',l,'unresolved',s,'seconds',round(time.monotonic()-t,3),flush=True)
 print('TOTAL',q,'nodes',nodes,'maxlen',maxlen,'unresolved R',unc,'seconds',time.monotonic()-t,flush=True)
