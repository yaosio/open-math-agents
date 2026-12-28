from audit_rows import E,G,prime
from math import prod,isqrt
import json,sys,time

def cheap(n,k):
 if E(k)<n:return True
 if n==0:return False
 t=0;u=n
 while u%3==0:u//=3;t+=1
 return k<3*t or G(k-3*t)<u

def run(rows,lo,hi,primes=True):
 t=time.perf_counter();M={r['m']:r['k'] for r in rows};K=2*hi-1;assert len(M)==len(rows)
 for a in range(K+1):
  for b in range(K+1-a):
   assert G(a)*G(b)<=G(a+b)
   if a and b:assert E(a)+E(b)<=E(a+b) and E(a)*E(b)<=E(a+b)
 for k in range(K+1):
  for t0 in range(K//3+2):
   if 3**t0<=1+E(max(0,k-1)):assert 3*t0<=k and ((1+E(max(0,k-1)))//3**t0<=G(k-3*t0) or k==3 and t0==0)
 def B(n,k,p):return cheap(n,k) or n<p and M.get(n,-1)>=k
 add=mul=0
 for r in rows:
  n,k,c=r['m'],r['k'],r['c'];assert 2<=n and k<=K and 2*c<=k and E(c)+E(k-c)<n
  fs=r['fs'];assert prod(p**e for p,e in fs)==n
  if primes:assert all(prime(p) for p,e in fs)
  z=r['addCode']
  for u in range(1,min(n,E(c-1)+1)):
   a=z%1000;z//=1000;assert a<k and B(u,a,n) and B(n-u,k-a-1,n);add+=1
  assert z==0
  ds=[1]
  for p,e in reversed(fs):ds=[p**i*d for i in range(e+1) for d in ds]
  z=r['code']
  for u in ds:
   v=n//u
   if not 1<u<=v:continue
   a=z%1000;z//=1000;assert a<k and B(u,a,n) and B(v,k-a-1,n);mul+=1
  assert z==0
 for n in range(lo,hi+1):assert M[2**n]>=2*n-1
 print('verified',len(rows),'rows',add,'add thresholds',mul,'mul thresholds','prime trial?',primes,'time',time.perf_counter()-t)
if __name__=='__main__':
 lo,hi=map(int,sys.argv[1:3]);run(json.load(open(f'intcomplexity/rows-{lo}-{hi}.json')),lo,hi,hi<=47)
