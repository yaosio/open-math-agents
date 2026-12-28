"""Analytic a=0 overflow reduction derived from the 5-bit counter and reset rules.
It covers N=n+1 with at least one set bit at even position. It is NOT a
nonhalting proof until this condition (or safe a=1 cases) is established.
"""
from phase import *
def v2(x):assert x>0;return (x&-x).bit_length()-1
def b(x):return (1<<x.bit_length())-1-x
def evenbit(x):
 # Test presence of an even indexed set bit
 mask=((1<<(2*((x.bit_length()+1)//2)))-1)//3
 return bool(x&mask)
def map0(n,k,trace=False):
 # D(n,0,2^k-1) -> shifted E3(n+1,1,2^k), then reset.
 N=n+1;M=1<<k;a=1;rounds=[]
 while N:
  j=v2(N);g=(1<<j)-1
  if g>b(M):return 'right-overflow',N,M,rounds
  N>>=j+1
  if j%2:
   M=(4*(M+g)+2*a+1)<<((5*j+1)//2);rounds.append(j)
   if N==0:return 'a1',0,M,rounds
  else:
   M=(4*(M+g)+2*a+1)<<(5*j//2);rounds.append(j)
   K=M.bit_length();nn=N+b(M)
   return 'a0',nn,K,rounds
 raise AssertionError()
def test():
 from overflow_samples import nextOverflow
 import random
 rng=random.Random(17);checks=0
 for k in range(1,11):
  for n in range(1<<k):
   if rng.random()>.2 and k>5:continue
   z=map0(n,k)
   if z[0]=='a0':
    actual=nextOverflow(n,k)
    assert (actual[0],actual[1],actual[2])==(z[1],0,z[2]),(n,k,z,actual)
    checks+=1
 print('Independent unit-map checks',checks,flush=True)
if __name__=='__main__':
 test()
 # Based on exact raw macro run, first stable a=0 all-ones overflow.
 n,k=268311340,29
 # The actual starting point is derived below independently in the verification script.
 import time,collections
 t=time.monotonic();hist=collections.Counter();min_mixed=1000000
 for it in range(1000000):
  assert n<(1<<k)
  N=n+1;h=N&(((1<<(2*((N.bit_length()+1)//2)))-1)//3)
  min_mixed=min(min_mixed,h.bit_count())
  z=map0(n,k)
  if z[0]!='a0':print('STOP DOMAIN',it,z[0],'n bits',n.bit_length(),'k',k,'evenbit',evenbit(N),'rounds',z[-1],flush=True);break
  n,k=z[1:3];hist[tuple(z[-1])]+=1
  if (it+1)%10000==0:print('cycles',it+1,'k',k,'min even bits',min_mixed,'seconds',round(time.monotonic()-t,3),flush=True)
  if time.monotonic()-t>35:break
 print('end',it+1,'k',k,'n parity',n%4,'min even bits',min_mixed,'patterns',hist.most_common(10),'elapsed',time.monotonic()-t)
