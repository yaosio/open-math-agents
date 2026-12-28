"""Exact-count version of the conditional flag-zero map. See README for proof/domain."""
from phase import *
from overflow_map import b,v2
import time,hashlib
def incr_count(n,m,g):
 return 40*g+10*(n.bit_count()-(n+g).bit_count())+4*(m.bit_count()-(m+g).bit_count())
def counted_map(n,k):
 N=n+1;M=1<<k
 assert 0<N<=1<<k
 cost=31+10*v2(N)+4*k
 jlist=[]
 while N:
  j=v2(N);g=(1<<j)-1
  assert N<=b(M)+1 and g<=b(M)
  cost+=incr_count(0,M,g)
  M+=g;N>>=j+1;jlist.append(j)
  if j%2:
   cost+=15*j+21
   M=(4*M+3)<<((5*j+1)//2)
   if N==0:return 'a1',N,M,cost,jlist
  else:
   cost+=15*j+14
   M=(4*M+3)<<(5*j//2)
   g=b(M);cost+=incr_count(N,M,g)
   return 'a0',N+g,M.bit_length(),cost,jlist
 raise AssertionError()
def seed():
 c=(0,0,0);steps=0;nseed,kseed=268311340,29
 target=enc(nseed,0,(1<<kseed)-1)
 for i in range(200000):
  if c==target:return nseed,kseed,steps,i
  c,t,g=macro_step(c)
  assert c is not None
  steps+=t
 raise AssertionError('did not reach seed')
def test():
 from overflow_samples import nextOverflow
 import random
 rng=random.Random(1729);checks=0
 for k in range(1,11):
  for n in range(1<<k):
   if k>5 and rng.random()>.2:continue
   z=counted_map(n,k)
   if z[0]=='a0':
    act=nextOverflow(n,k)
    assert (z[1],0,z[2],z[3])==act[:4],(n,k,z,act)
    checks+=1
 print('exact configuration AND step count tests',checks,flush=True)
def run(cycles):
 n,k,steps,i=seed();print('blank to seed',n,k,steps,'macro calls',i,flush=True)
 start=time.monotonic()
 for i in range(cycles):
  z=counted_map(n,k)
  if z[0]!='a0':
   print('out of domain',i,z[:3]);break
  n,k,cost=z[1:4];steps+=cost
  if (i+1)%10000==0:print(i+1,'cycles, right counter bits',k,'step count bitlength',steps.bit_length(),'seconds',round(time.monotonic()-start,3),flush=True)
 print('final',i+1,'k',k,'step count bitlength',steps.bit_length(),'decimal digit lower bound',int((steps.bit_length()-1)*.3010299956639812)+1,'sha256 hex step count',hashlib.sha256(hex(steps).encode()).hexdigest(),'time',time.monotonic()-start,flush=True)
if __name__=='__main__':
 import sys
 test();run(int(sys.argv[1]) if len(sys.argv)>1 else 100000)
