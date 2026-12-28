"""Exact two-ended counter shortcut including fixed-width aligned suffixes.
See macro.py for ordinary transition and block encoding.
"""
from macro import *
import time
def rawD(c):
 q,l,r=c
 if q!=3:return None
 x=(l<<1)|(r&1);r>>=1
 if r&7!=5:return None
 a=(r>>3)&1;r>>=4
 if not r:return None
 m=0;i=0
 while r:
  if not r&1:return None
  m|=((r>>1)&1)<<i;r>>=2;i+=1
 if m.bit_length()!=i:return None
 return x,a,m
def rawenc(x,a,m):
 return 3,x>>1,((5+8*a+(R(m)<<4))<<1)|(x&1)
def parse(x):
 t=k=0
 while x and x&15==0:
  t|=((x>>4)&1)<<k;k+=1;x>>=5
 return x,k,t
def skip(c):
 d=rawD(c)
 if d is None:return c,0,0
 x,a,m=d
 b=(1<<m.bit_length())-1-m
 if not b:return c,0,0
 high,k,n=parse(x)
 g=min(b,(1<<k)-1-n) if high else b
 if not g:return c,0,0
 nn,mm=n+g,m+g
 # Telescoping count of trailing-one carries on both counters.
 count=40*g+10*(n.bit_count()-nn.bit_count())+4*(m.bit_count()-mm.bit_count())
 xx=(high<<(5*k))|L(nn)
 return rawenc(xx,a,mm),g,count
def macro_step(c):
 nc,g,t=skip(c)
 if g:return nc,t,g
 z=bulk(*c)
 if z is None:return None,0,0
 return z[:3],z[3],0
def test():
 import random
 rng=random.Random(42);num=0
 for _ in range(2000):
  k=rng.randrange(1,6);n=rng.randrange(1<<k);h=rng.randrange(128)
  # Fixed-width part, high can be arbitrary. Never allow carry into high in test.
  m=rng.randrange(1,64);a=rng.randrange(2)
  x=(h<<(5*k))|L(n);c=rawenc(x,a,m)
  nc,g,t=skip(c)
  if not g:continue
  assert t<100000
  for i in range(t):
   c=step(*c)
   assert c is not None
  assert c==nc,(k,n,h,a,m,g,t,c,nc)
  num+=1
 print('Exact shortcut and exact time verified for',num,'random aligned suffixes',flush=True)
def main():
 import sys
 cap=int(sys.argv[1]) if len(sys.argv)>1 else 200000
 c=(0,0,0);steps=skips=events=0;start=time.monotonic();dzeros=0
 for i in range(cap):
  if rawD(c):
   x,a,m=rawD(c)
   if x==0:dzeros+=1
  nc,t,g=macro_step(c)
  if nc is None:
   print('HALT',steps,flush=True);break
  c=nc;steps+=t;skips+=g;events+=bool(g)
  if (i+1)%10000==0:
   print('macro events',i+1,'counter jumps',events,'exact step bitlen',steps.bit_length(),'digits',int((steps.bit_length()-1)*0.3010299957)+1,'tape bits',c[1].bit_length()+c[2].bit_length(),'D0 visits',dzeros,'seconds',round(time.monotonic()-start,3),flush=True)
 print('final',i+1,'steps bits',steps.bit_length(),'time',time.monotonic()-start,flush=True)
 # Python can store exact integer in hex without digit-limit issue.
 import json
 from pathlib import Path
 Path('bb6-26/results/checkpoint.json').write_text(json.dumps(dict(q=c[0],l=hex(c[1]),r=hex(c[2]),steps=hex(steps),jumps=events,macro=i+1,skipped=hex(skips))))
if __name__=='__main__':test();main()
